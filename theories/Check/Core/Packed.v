Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Core.Tables Cyclith.Check.Core.Layout Cyclith.Check.Core.Hierarchy.
Local Open Scope N_scope.

Definition exprType (e : Expr) := result_type
  (match e with
   | EConstant a _ | ERead a _ | EConvert a _ _ | EUnary a _ _
   | EBinary a _ _ _ | EConditional a _ _ _ | EConcat a _ | EReplicate a _ _
   | ESelect a _ _ | EMember a _ _ | ECall a _ _ | EBuiltinValue a _ _
   | EAggregate a _ _ _ => a end).

(* IEEE 1800-2023 §§11.6–11.8: compare effective operands after Slang
   propagation. The static state domain can differ (e.g. division); it
   is not part of the width/sign contract for two-state evaluation. *)
Definition numeric (p : PackedInfo) := (width p, packed_sign p).
Definition truth := (1, Unsigned).
Definition unaryResult (op : UnaryOp) (x : PackedInfo) :=
  match op with UPlus | UNeg | UBitNot => numeric x | _ => truth end.

Inductive BinaryRule := Common | Comparison | Logical | Shift.
Definition binaryRule (op : BinaryOp) :=
  match op with
  | BAdd | BSub | BMul | BDiv | BMod | BAnd | BOr | BXor | BXnor => Common
  | BEq | BNe | BLt | BLe | BGt | BGe => Comparison
  | BLogicalAnd | BLogicalOr => Logical
  | BShl | BShr | BAshl | BAshr => Shift
  end.
Definition BinaryOK op x y p : Prop :=
  match binaryRule op with
  | Common => numeric x = numeric y /\ numeric p = numeric x
  | Comparison => numeric x = numeric y /\ numeric p = truth
  | Logical => numeric p = truth
  | Shift => numeric p = numeric x
  end.
Definition numeric_dec : forall a b : N * Signedness, {a = b} + {a <> b}.
Proof. decide equality; [decide equality|apply N.eq_dec]. Defined.
Definition sameNum a b := if numeric_dec a b then true else false.
Definition binaryOKb op x y p :=
  match binaryRule op with
  | Common => sameNum (numeric x) (numeric y) && sameNum (numeric p) (numeric x)
  | Comparison => sameNum (numeric x) (numeric y) && sameNum (numeric p) truth
  | Logical => sameNum (numeric p) truth
  | Shift => sameNum (numeric p) (numeric x)
  end.
Lemma sameNum_spec a b : sameNum a b = true <-> a = b.
Proof. unfold sameNum. destruct (numeric_dec a b); intuition congruence. Qed.
Lemma binaryOKb_spec op x y p : binaryOKb op x y p = true <-> BinaryOK op x y p.
Proof.
  unfold binaryOKb, BinaryOK. destruct (binaryRule op);
    rewrite ?andb_true_iff, !sameNum_spec; reflexivity.
Qed.

Section PackedCore.
Context (d : TypedDesign).
Definition PackedAt i p := exists h, HasLayout d h i (Packed p).
Definition packedAtb i :=
  match layoutOf d (List.length (type_table d)) i with
  | Some (Packed p) => Some p | _ => None end.
Lemma packedAtb_sound i p : packedAtb i = Some p -> PackedAt i p.
Proof.
  unfold packedAtb. destruct (layoutOf _ _ _) as [[q|? ?]|] eqn:E; try discriminate.
  intro H; inversion H; subst. exists (List.length (type_table d)). now apply layoutOf_sound.
Qed.

(* Read compatibility uses the declared layout, not a spelling or alias ID.
   Scope visibility is a separate use-site obligation. Bit-stream casts
   need a different rule for unpacked operands (§6.24.3). *)
Definition ordinary (cv : Conversion) :=
  match conversion_kind cv with CBitstream => false | _ => true end.
(* IEEE 1800-2023 §§7.2, 11.5: aliases preserve the identity of the
   underlying structure. Equal widths alone cannot establish membership. *)
Inductive Underlying : TypeId -> TypeId -> TypeDesc -> Prop :=
| DirectType : forall i e, In (i,e) (type_table d) -> Underlying i i (type_desc e)
| AliasStep : forall i e def j k ty, In (i,e) (type_table d) ->
    type_desc e = TyAlias def j -> Underlying j k ty -> Underlying i k ty.

Fixpoint underlying (n : nat) (i : TypeId) : option (TypeId * TypeDesc) :=
  match n with
  | O => None
  | S h => match table_lookup type_id_eq_dec i (type_table d) with
    | None => None
    | Some e => match type_desc e with
      | TyAlias _ j => underlying h j
      | ty => Some (i,ty) end end
  end.
Lemma underlying_sound n i k ty : underlying n i = Some (k,ty) -> Underlying i k ty.
Proof.
  revert i. induction n as [|n IH]; intro i; [discriminate|].
  cbn [underlying]. destruct (table_lookup _ _ _) as [e|] eqn:E; [|discriminate].
  apply lookup_in in E. pose proof (DirectType i e E) as D.
  destruct (type_desc e) eqn:T; intro H; try (inversion H; subst; exact D).
  eapply AliasStep; eauto.
Qed.
Definition resolve := underlying (List.length (type_table d)).
Definition MemberOK i fi p := exists k def fs q,
  Underlying i k (TyPackedStruct def fs q) /\ In fi (items fs) /\
  HasRow (field_table d) fi (fun f => field_owner f = k /\ PackedAt (field_type f) p).

(* Enum bases may themselves be packed arrays (IEEE 1800-2023 §6.19).
   Strip both aliases and enums when resolving the indexed/selected target,
   matching Activation's Spec/Operators.dimension, while keeping Underlying
   alias-only so MemberOK still preserves struct identity. The viaEnum flag
   tracks whether a TyEnum was traversed so adjusted produces an unsigned
   element matching Slang v9.1 SelectExpressions.cpp. *)
Inductive PackedTarget : bool -> TypeId -> TypeId -> TypeDesc -> Prop :=
| PackedTargetDirect : forall i e, In (i,e) (type_table d) ->
    (forall def j, type_desc e <> TyAlias def j) ->
    (forall def j p ms, type_desc e <> TyEnum def j p ms) ->
    PackedTarget false i i (type_desc e)
| PackedTargetAlias : forall viaEnum i e def j k ty, In (i,e) (type_table d) ->
    type_desc e = TyAlias def j -> PackedTarget viaEnum j k ty -> PackedTarget viaEnum i k ty
| PackedTargetEnum : forall viaEnum i e def j p ms k ty, In (i,e) (type_table d) ->
    type_desc e = TyEnum def j p ms -> PackedTarget viaEnum j k ty -> PackedTarget true i k ty.

Fixpoint packedTarget (n : nat) (i : TypeId) : option (bool * TypeId * TypeDesc) :=
  match n with
  | O => None
  | S h => match table_lookup type_id_eq_dec i (type_table d) with
    | None => None
    | Some e => match type_desc e with
      | TyAlias _ j => packedTarget h j
      | TyEnum _ j _ _ => match packedTarget h j with
          | Some (_, k, ty) => Some (true, k, ty) | None => None end
      | ty => Some (false, i, ty) end end
  end.
Lemma packedTarget_sound n i viaEnum k ty :
  packedTarget n i = Some (viaEnum, k, ty) -> PackedTarget viaEnum i k ty.
Proof.
  revert i viaEnum. induction n as [|n IH]; intros i viaEnum; [discriminate|].
  cbn [packedTarget]. destruct (table_lookup _ _ _) as [e|] eqn:E; [|discriminate].
  apply lookup_in in E.
  destruct (type_desc e) as [| | | |def j p ms|def j] eqn:T; intro H;
    try (inversion H; subst; rewrite <- T; eapply PackedTargetDirect;
         [exact E|rewrite T; discriminate|rewrite T; discriminate]).
  - destruct (packedTarget n j) as [[[v k'] ty']|] eqn:P; [|discriminate].
    inversion H; subst. eapply PackedTargetEnum; [exact E|exact T|exact (IH _ _ P)].
  - eapply PackedTargetAlias; [exact E|exact T|exact (IH _ _ H)].
Qed.

(* Slang getIndexedType considers the direct type before unsigned
   adjustment. A part-select always returns an unsigned packed value.
   Dynamic address validity is checked by Safe, not by this shape rule. *)
Definition unsignedInfo q := Build_PackedInfo (packed_width q) Unsigned (declared_state q).
Definition bitInfo q := Build_PackedInfo 1 Unsigned (declared_state q).
Definition selectable (viaEnum : bool) ty := match ty with
  | TyIntegral a => match atom a with AtomBit | AtomLogic | AtomReg => viaEnum | _ => true end
  | TyPackedStruct _ _ _ => true
  | _ => false end.
Definition stripsElementSign j :=
  match table_lookup type_id_eq_dec j (type_table d) with
  | Some e => match type_desc e with
    | TyIntegral _ | TyPackedArray _ _ _ => true
    | _ => false end
  | None => false end.
Definition adjusted (viaEnum : bool) i k j base q :=
  if viaEnum then unsignedInfo q
  else if type_id_eq_dec i k then
    match packed_sign base with
    | Signed => if stripsElementSign j then unsignedInfo q else q
    | Unsigned => q end
  else q.
Definition Element i base el := exists viaEnum k ty, PackedTarget viaEnum i k ty /\
  match ty with
  | TyPackedArray _ j _ => exists q, PackedAt j q /\ el = adjusted viaEnum i k j base q
  | _ => selectable viaEnum ty = true /\ el = bitInfo base end.
Definition elementOf i base := match packedTarget (List.length (type_table d)) i with
  | Some (viaEnum, k, ty) => match ty with
    | TyPackedArray _ j _ => option_map (adjusted viaEnum i k j base) (packedAtb j)
    | _ => if selectable viaEnum ty then Some (bitInfo base) else None end
  | None => None end.
Lemma elementOf_sound i base el : elementOf i base = Some el -> Element i base el.
Proof.
  unfold elementOf. destruct (packedTarget _ _) as [[[viaEnum k] ty]|] eqn:E; [|discriminate].
  intro H. exists viaEnum, k, ty. split; [now apply packedTarget_sound in E|].
  destruct ty as [a|r j p| | | | ]; try discriminate;
    try (destruct (selectable viaEnum _) eqn:S in H; [split; congruence|discriminate]);
    try (split; [reflexivity|now inversion H]).
  destruct (packedAtb j) as [q|] eqn:Q; [|discriminate]. exists q.
  split; [now apply packedAtb_sound|now inversion H].
Qed.
Definition selectionNumeric s el := match s with
  | ElementIndex _ => numeric el
  | FixedPart r => (extent r * width el, Unsigned)
  | IndexedPartUp _ n | IndexedPartDown _ n => (N.pos n * width el, Unsigned) end.
Definition SelectionOK i base s p := exists el, Element i base el /\
  numeric p = selectionNumeric s el /\ declared_state p = declared_state el.
Definition state_dec : forall a b : StateDomain, {a=b}+{a<>b}.
Proof. decide equality. Defined.
Definition selectionb i base s p := match elementOf i base with
  | Some el => sameNum (numeric p) (selectionNumeric s el) &&
      (if state_dec (declared_state p) (declared_state el) then true else false)
  | None => false end.
Lemma selectionb_sound i base s p : selectionb i base s p = true -> SelectionOK i base s p.
Proof.
  unfold selectionb. destruct (elementOf _ _) as [el|] eqn:E; [|discriminate].
  rewrite andb_true_iff, sameNum_spec. intros [N D]. exists el.
  split; [now apply elementOf_sound|]. split; [assumption|].
  destruct (state_dec _ _) in D; congruence.
Qed.

Definition matchesPacked i p :=
  match packedAtb i with Some q => if packed_dec q p then true else false | None => false end.
Lemma matchesPacked_sound i p : matchesPacked i p = true -> PackedAt i p.
Proof.
  unfold matchesPacked. destruct (packedAtb i) as [q|] eqn:E; [|discriminate].
  destruct (packed_dec q p); [subst; now apply packedAtb_sound in E|discriminate].
Qed.

Definition memberbPacked i fi p := match resolve i with
  | Some (k,TyPackedStruct _ fs _) => memberb field_id_eq_dec fi (items fs) &&
      rowb field_id_eq_dec (field_table d) fi (fun f =>
        if type_id_eq_dec (field_owner f) k then matchesPacked (field_type f) p else false)
  | _ => false end.
Lemma memberbPacked_sound i fi p : memberbPacked i fi p = true -> MemberOK i fi p.
Proof.
  unfold memberbPacked, resolve. destruct (underlying _ _) as [[k ty]|] eqn:E; [|discriminate].
  destruct ty as [| | |def fs q| |]; try discriminate. rewrite andb_true_iff.
  intros [M R]. exists k,def,fs,q. split; [now apply underlying_sound in E|].
  split; [unfold memberb in M; destruct (in_dec _ _ _) in M; congruence|].
  eapply rowb_sound; [|exact R]. intros f H. cbn beta in H. destruct (type_id_eq_dec (field_owner f) k) in H; [|discriminate].
  split; [assumption|now apply matchesPacked_sound].
Qed.

End PackedCore.
