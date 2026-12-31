Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Core.Layout Cyclith.Check.Core.Hierarchy Cyclith.Check.Core.Expr Cyclith.Check.Core.Target.
Import ListNotations.

(* IEEE 1800-2023 §§10.4.1–10.4.2: procedural destinations are variables;
   an automatic variable cannot survive as an NBA destination. Traverse
   only storage leaves, never symbols read by an index expression. *)
Fixpoint destinations (l : LValue) : list SymbolId := match l with
  | LSymbol _ i => [i]
  | LSelect _ x _ | LMember _ x _ => destinations x
  | LConcat _ xs => destinationList xs end
with destinationList (xs : LValueSeq) : list SymbolId := match xs with
  | LNil => []
  | LCons x rest => List.app (destinations x) (destinationList rest) end.

Definition Procedural (k : AssignKind) (s : Symbol) :=
  net_kind s = NoNet /\ value_role s <> InternalNet /\
  (k = Nonblocking -> symbol_lifetime s = StaticLifetime).
Definition proceduralb (k : AssignKind) (s : Symbol) :=
  match net_kind s, value_role s with
  | WireNet, _ | _, InternalNet => false
  | _, _ => match k, symbol_lifetime s with
            | Nonblocking, AutomaticLifetime => false | _, _ => true end end.
Lemma proceduralb_sound k s : proceduralb k s = true -> Procedural k s.
Proof.
  unfold proceduralb, Procedural. destruct (net_kind s), (value_role s), k,
    (symbol_lifetime s); intro H; try discriminate; repeat split; congruence.
Qed.

(* §11.4.2: the LValueReference in Slang's compound RHS denotes the
   captured old value. Substitute its typing view only, preserving every
   conversion. This construction is not an executable desugaring. *)
Definition conversionView (a : NodeAnn) (cv : Conversion) x :=
  EConvert (Build_ExprAnn a (conversion_to cv)) cv x.
Fixpoint capturedType (x : CapturedInput) := match x with
  | CapturedOld i => i | CapturedConvert _ inner => capturedType inner end.
Fixpoint capturedView a old (x : CapturedInput) := match x with
  | CapturedOld _ => old
  | CapturedConvert cv inner => conversionView a cv (capturedView a old inner) end.
Fixpoint operation (ctx : CompoundContext) := match ctx with
  | CompoundBinary _ op x _ => (op,capturedType x)
  | CompoundConvert _ inner => operation inner end.
Fixpoint compoundView a old (ctx : CompoundContext) := match ctx with
  | CompoundBinary ann op x y => EBinary ann op (capturedView a old x) y
  | CompoundConvert cv inner => conversionView a cv (compoundView a old inner) end.
Definition rhsView (a : Assignment) := match assignment_rhs a with
  | DirectRhs x => x
  | CompoundRhs ctx => compoundView (assignment_ann a) (targetView (assignment_target a)) ctx end.

Definition CompoundOp (op : BinaryOp) :=
  In op [BAdd; BSub; BMul; BDiv; BMod; BAnd; BOr; BXor; BShl; BShr; BAshl; BAshr].
Definition compoundOpb op := match op with
  | BAdd | BSub | BMul | BDiv | BMod | BAnd | BOr | BXor
  | BShl | BShr | BAshl | BAshr => true
  | _ => false end.
Definition RhsForm (a : Assignment) : Prop := match assignment_rhs a with
  | DirectRhs _ => True
  | CompoundRhs ctx => assignment_kind a = Blocking /\ CompoundOp (fst (operation ctx)) /\
      snd (operation ctx) = exprType (targetView (assignment_target a)) end.
Definition rhsFormb (a : Assignment) := match assignment_rhs a with
  | DirectRhs _ => true
  | CompoundRhs ctx => match assignment_kind a with
    | Nonblocking => false
    | Blocking => compoundOpb (fst (operation ctx)) &&
        if type_id_eq_dec (snd (operation ctx)) (exprType (targetView (assignment_target a)))
        then true else false end end.
Lemma rhsFormb_sound a : rhsFormb a = true -> RhsForm a.
Proof.
  unfold rhsFormb, RhsForm. destruct (assignment_rhs a) as [|ctx]; [auto|].
  destruct (assignment_kind a); [|discriminate]. rewrite andb_true_iff. intros [O T].
  split; [reflexivity|]. split.
  - unfold CompoundOp. destruct (fst (operation ctx)); try discriminate; simpl; tauto.
  - destruct (type_id_eq_dec _ _) in T; congruence.
Qed.

Section Assignments.
Context (d : TypedDesign) (o : Owner).
Definition UniformLifetime (xs : list SymbolId) : Prop :=
  Forall (fun i => HasRow (symbol_table d) i (fun s => symbol_lifetime s = StaticLifetime)) xs \/
  Forall (fun i => HasRow (symbol_table d) i (fun s => symbol_lifetime s = AutomaticLifetime)) xs.
Definition allLifetimeb (life : Lifetime) (xs : list SymbolId) : bool :=
  forallb (fun i => rowb symbol_id_eq_dec (symbol_table d) i
    (fun s => match symbol_lifetime s, life with
      | StaticLifetime, StaticLifetime | AutomaticLifetime, AutomaticLifetime => true
      | _, _ => false end)) xs.
Lemma allLifetimeb_sound life xs : allLifetimeb life xs = true ->
  Forall (fun i => HasRow (symbol_table d) i (fun s => symbol_lifetime s = life)) xs.
Proof.
  unfold allLifetimeb. rewrite forallb_forall, Forall_forall. intros H i M.
  eapply rowb_sound; [|exact (H i M)].
  intros s E. cbn beta in E. destruct (symbol_lifetime s), life; congruence.
Qed.
Definition uniformLifetimeb (xs : list SymbolId) : bool :=
  allLifetimeb StaticLifetime xs || allLifetimeb AutomaticLifetime xs.
Lemma uniformLifetimeb_sound xs : uniformLifetimeb xs = true -> UniformLifetime xs.
Proof.
  unfold uniformLifetimeb, UniformLifetime. rewrite orb_true_iff.
  intros [S|A]; [left|right]; now apply allLifetimeb_sound.
Qed.
Definition WFAssignment (a : Assignment) :=
  (RhsForm a /\ UniformLifetime (destinations (assignment_target a))) /\
  Forall (fun i => HasRow (symbol_table d) i (Procedural (assignment_kind a)))
    (destinations (assignment_target a)) /\
  exists l, WFTarget d o (assignment_target a) l /\ WFExpr d (rhsView a) l.
Definition checkAssignment (a : Assignment) :=
  rhsFormb a && uniformLifetimeb (destinations (assignment_target a)) &&
  forallb (fun i => rowb symbol_id_eq_dec (symbol_table d) i
    (proceduralb (assignment_kind a))) (destinations (assignment_target a)) &&
  match inferTarget d o (assignment_target a), inferExpr d (rhsView a) with
  | Some l, Some r => if layout_dec l r then true else false
  | _, _ => false end.
Theorem checkAssignment_sound a : checkAssignment a = true -> WFAssignment a.
Proof.
  unfold checkAssignment, WFAssignment. rewrite !andb_true_iff. intros [[[F U] D] H].
  split; [split; [now apply rhsFormb_sound|now apply uniformLifetimeb_sound]|]. split.
  - apply Forall_forall. rewrite forallb_forall in D. intros i M.
    specialize (D i M). eapply rowb_sound; [apply proceduralb_sound|exact D].
  - destruct (inferTarget d o (assignment_target a)) as [l|] eqn:L; [|discriminate].
    destruct (inferExpr d (rhsView a)) as [r|] eqn:R; [|discriminate].
    destruct (layout_dec l r); [subst r|discriminate]. exists l.
    split; [now apply inferTarget_sound|now apply inferExpr_sound].
Qed.
End Assignments.
