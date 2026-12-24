Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Core.Tables.
Import ListNotations.
Local Open Scope N_scope.

(* IEEE 1800-2023 §§6.11, 7.4. Slang reports the effective signedness,
   including explicit overrides. The atom fixes width and state domain. *)
Definition atomShape (a : IntegralAtom) : N * StateDomain :=
  match a with
  | AtomBit => (1, DeclaredTwoState)
  | AtomLogic | AtomReg => (1, DeclaredFourState)
  | AtomByte => (8, DeclaredTwoState)
  | AtomShortint => (16, DeclaredTwoState)
  | AtomInt => (32, DeclaredTwoState)
  | AtomLongint => (64, DeclaredTwoState)
  | AtomInteger => (32, DeclaredFourState)
  | AtomTime => (64, DeclaredFourState)
  end.

Definition extent (r : DeclRange) := N.succ (Z.abs_N (range_left r - range_right r)).
Definition width (p : PackedInfo) := N.pos (packed_width p).
Definition shape (p : PackedInfo) := (width p, declared_state p).
Definition joinState (a b : StateDomain) :=
  match a, b with DeclaredTwoState, DeclaredTwoState => DeclaredTwoState
                | _, _ => DeclaredFourState end.
Definition items {A} (xs : NonEmpty A) := ne_head xs :: ne_tail xs.

(* Packed indexing still uses the original TypeDesc. Keep unpacked bounds
   here because each dimension contributes a separate runtime container. *)
Inductive Layout :=
| Packed : PackedInfo -> Layout
| Unpacked : DeclRange -> Layout -> Layout.

Section Rules.
Context (d : TypedDesign).

(* §7.2.1: the first declared member occupies the most significant bits.
   Hence the width of the suffix is FieldSymbol::bitOffset. *)
Fixpoint Fields (child : TypeId -> Layout -> Prop) (owner : TypeId)
    (index : N) (ids : list FieldId) (total : N * StateDomain) : Prop :=
  match ids with
  | [] => total = (0, DeclaredTwoState)
  | i :: rest => exists f p w state,
      In (i,f) (field_table d) /\ field_owner f = owner /\
      declaration_index f = index /\ packed_lsb_offset f = w /\
      child (field_type f) (Packed p) /\
      Fields child owner (N.succ index) rest (w,state) /\
      total = (width p + w, joinState (declared_state p) state)
  end.

(* A finite derivation has a height bound. Every type edge, including one
   through a field or an alias, must lead to a strictly smaller derivation. *)
Fixpoint HasLayout (height : nat) (i : TypeId) (l : Layout) : Prop :=
  match height with
  | O => False
  | S h => exists e, In (i,e) (type_table d) /\
    match type_desc e with
    | TyIntegral a => shape (atomic_packed a) = atomShape (atom a) /\ l = Packed (atomic_packed a)
    | TyAlias def j => Resolves (definition_table d) def /\ HasLayout h j l
    | TyUnpackedArray r j => exists el, HasLayout h j el /\ l = Unpacked r el
    | TyPackedArray r j p => exists q, HasLayout h j (Packed q) /\
        shape p = (extent r * width q, declared_state q) /\ l = Packed p
    | TyPackedStruct def fs p => Resolves (definition_table d) def /\
        Fields (HasLayout h) i 0 (items fs) (shape p) /\ l = Packed p
    | TyEnum def j p ms => Resolves (definition_table d) def /\ HasLayout h j (Packed p) /\
        Forall (fun m => N.of_nat (List.length (enum_bits m)) = width p /\
          Resolves (symbol_table d) (enum_symbol m)) (items ms) /\ l = Packed p
    end
  end.

Definition WFLayouts := forall i e, In (i,e) (type_table d) ->
  exists h l, HasLayout h i l.

Definition shape_dec : forall a b : N * StateDomain, {a = b} + {a <> b}.
Proof. decide equality; [decide equality | apply N.eq_dec]. Defined.
Definition packed_dec : forall a b : PackedInfo, {a = b} + {a <> b}.
Proof. decide equality; try apply Pos.eq_dec; decide equality. Defined.

Fixpoint fieldsOf (child : TypeId -> option Layout) (owner : TypeId)
    (index : N) (ids : list FieldId) : option (N * StateDomain) :=
  match ids with
  | [] => Some (0, DeclaredTwoState)
  | i :: rest =>
    match table_lookup field_id_eq_dec i (field_table d) with
    | Some f =>
      if type_id_eq_dec (field_owner f) owner then
      if N.eq_dec (declaration_index f) index then
      match child (field_type f) with
      | Some (Packed p) =>
        match fieldsOf child owner (N.succ index) rest with
        | Some (w,state) => if N.eq_dec (packed_lsb_offset f) w then
            Some (width p + w, joinState (declared_state p) state) else None
        | None => None end
      | _ => None end else None else None
    | None => None end
  end.

Lemma fieldsOf_sound child (P : TypeId -> Layout -> Prop)
    (IH : forall i l, child i = Some l -> P i l) owner ids index total :
  fieldsOf child owner index ids = Some total -> Fields P owner index ids total.
Proof.
  revert index total. induction ids as [|i ids step]; intros index total; simpl.
  - congruence.
  - destruct (table_lookup _ _ _) as [f|] eqn:F; [|discriminate].
    destruct (type_id_eq_dec _ _), (N.eq_dec (declaration_index f) index); try discriminate.
    destruct (child _) as [[p|r el]|] eqn:C; try discriminate.
    destruct (fieldsOf _ _ _ _) as [[w state]|] eqn:R; [|discriminate].
    destruct (N.eq_dec _ _); [|discriminate]. intro E; inversion E; subst total.
    exists f,p,w,state. apply lookup_in in F. repeat split; auto.
Qed.

(* The bound is derived from the finite table, not the importer's resource
   cap. Exhaustion supplies no witness, in particular for cyclic aliases. *)
Fixpoint layoutOf (height : nat) (i : TypeId) : option Layout :=
  match height with
  | O => None
  | S h => match table_lookup type_id_eq_dec i (type_table d) with
    | None => None
    | Some e =>
      let defined := resolvesb definition_id_eq_dec (definition_table d) in
      match type_desc e with
      | TyIntegral a => if shape_dec (shape (atomic_packed a)) (atomShape (atom a))
                        then Some (Packed (atomic_packed a)) else None
      | TyAlias def j => if defined def then layoutOf h j else None
      | TyUnpackedArray r j => option_map (Unpacked r) (layoutOf h j)
      | TyPackedArray r j p => match layoutOf h j with
        | Some (Packed q) => if shape_dec (shape p) (extent r * width q, declared_state q)
                             then Some (Packed p) else None
        | _ => None end
      | TyPackedStruct def fs p => if defined def then
          match fieldsOf (layoutOf h) i 0 (items fs) with
          | Some s => if shape_dec (shape p) s then Some (Packed p) else None
          | None => None end else None
      | TyEnum def j p ms => if defined def then
          match layoutOf h j with
          | Some (Packed q) => if packed_dec p q then
              if forallb (fun m => (N.of_nat (List.length (enum_bits m)) =? width p) &&
                resolvesb symbol_id_eq_dec (symbol_table d) (enum_symbol m)) (items ms)
              then Some (Packed p) else None else None
          | _ => None end else None
      end
    end
  end.

Theorem layoutOf_sound h i l : layoutOf h i = Some l -> HasLayout h i l.
Proof.
  revert i l. induction h as [|h IH]; intros i l; [discriminate|].
  cbn [layoutOf HasLayout].
  destruct (table_lookup _ _ _) as [e|] eqn:F; [|discriminate].
  intro H. exists e. split; [now apply lookup_in in F|].
  destruct (type_desc e) as [a|r j p|r j|def fs p|def j p ms|def j];
    try (destruct (resolvesb definition_id_eq_dec (definition_table d) def) eqn:D;
         [apply resolvesb_sound in D|discriminate]).
  - destruct (shape_dec _ _) in H; [split; congruence|discriminate].
  - destruct (layoutOf h j) as [[q|? ?]|] eqn:C; try discriminate.
    destruct (shape_dec _ _) in H; [|discriminate]. exists q. split; [now apply IH|]. split; congruence.
  - destruct (layoutOf h j) as [el|] eqn:C; [|discriminate]. exists el.
    split; [now apply IH|now inversion H].
  - destruct (fieldsOf _ _ _ _) as [s|] eqn:S in H; [|discriminate].
    destruct (shape_dec _ _) as [E|] in H; [|discriminate]. subst s.
    split; [assumption|]. split; [exact (fieldsOf_sound _ _ IH _ _ _ _ S)|congruence].
  - destruct (layoutOf h j) as [[q|? ?]|] eqn:C; try discriminate.
    destruct (packed_dec _ _) in H; [subst q|discriminate].
    destruct (forallb _ _) eqn:A in H; [|discriminate].
    split; [assumption|]. split; [now apply IH|]. split; [|congruence].
    apply Forall_forall. rewrite forallb_forall in A. intros m M.
    specialize (A m M). rewrite andb_true_iff, N.eqb_eq in A.
    destruct A as [W R]. split; [exact W|now apply resolvesb_sound in R].
  - split; [assumption|now apply IH].
Qed.

Definition checkLayouts := forallb (fun row =>
  match layoutOf (List.length (type_table d)) (fst row) with
  | Some _ => true | None => false end) (type_table d).

Theorem checkLayouts_sound : checkLayouts = true -> WFLayouts.
Proof.
  unfold checkLayouts. rewrite forallb_forall. intros H i e M.
  specialize (H (i,e) M). cbn [fst] in H.
  destruct (layoutOf _ _) as [l|] eqn:E in H; [|discriminate].
  exists (List.length (type_table d)), l. now apply layoutOf_sound.
Qed.
End Rules.
