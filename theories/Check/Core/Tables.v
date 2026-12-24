Require Import Cyclith.IR.IR.
Import ListNotations.

(* Cyclith keys identify elaborated objects, not source names. Even duplicate
   copies of an identical row would make enumeration count an object twice. *)
Definition UniqueKeys {I A} (rows : FiniteTable I A) := NoDup (map fst rows).
Definition Resolves {I A} (rows : FiniteTable I A) (k : I) :=
  exists v, In (k, v) rows.

Section Lookup.
  Context {I A : Type} (dec : forall x y : I, {x = y} + {x <> y}).

  Lemma lookup_in (rows : FiniteTable I A) k v :
    table_lookup dec k rows = Some v -> In (k, v) rows.
  Proof.
    induction rows as [|[i a] tail IH]; simpl; [discriminate|].
    destruct (dec k i) as [->|_].
    - intros H; inversion H; now left.
    - intros H; right; now apply IH.
  Qed.

  Theorem lookup_spec (rows : FiniteTable I A) k v :
    UniqueKeys rows -> (table_lookup dec k rows = Some v <-> In (k, v) rows).
  Proof.
    intro H; split; [apply lookup_in|].
    unfold UniqueKeys in H. induction rows as [|[i a] tail IH]; simpl; [tauto|].
    inversion H as [|? ? fresh unique]; subst.
    intros [E|member].
    - inversion E; subst. destruct (dec k k); congruence.
    - destruct (dec k i) as [->|_].
      + exfalso; apply fresh. exact (in_map fst tail (i,v) member).
      + now apply IH.
  Qed.

  Definition resolvesb (rows : FiniteTable I A) (k : I) : bool :=
    match table_lookup dec k rows with Some _ => true | None => false end.

  Lemma resolvesb_sound (rows : FiniteTable I A) k :
    resolvesb rows k = true -> Resolves rows k.
  Proof.
    unfold resolvesb. destruct (table_lookup dec k rows) as [v|] eqn:E; [|discriminate].
    intros _. exists v. now apply lookup_in.
  Qed.

  Fixpoint uniqueKeysb (rows : FiniteTable I A) : bool :=
    match rows with
    | [] => true
    | (k, _) :: tail => negb (resolvesb tail k) && uniqueKeysb tail
    end.

  Lemma uniqueKeysb_spec (rows : FiniteTable I A) :
    uniqueKeysb rows = true <-> UniqueKeys rows.
  Proof.
    unfold UniqueKeys. induction rows as [|[i a] tail IH]; simpl.
    - split; constructor.
    - rewrite andb_true_iff, negb_true_iff, IH, NoDup_cons_iff.
      unfold resolvesb. destruct (table_lookup dec i tail) as [v|] eqn:E.
      + assert (H : In i (map fst tail)).
        { apply (in_map fst tail (i,v)). now apply lookup_in. }
        split; intros [F _]; [discriminate|contradiction].
      + split; intros [_ U]; split; try assumption; try reflexivity.
        intros H. apply in_map_iff in H. destruct H as [[j v] [H M]].
        simpl in H; subst j. apply (lookup_spec tail i v U) in M. congruence.
  Qed.
End Lookup.

Definition roots (d : TypedDesign) := ne_head (design_roots d) :: ne_tail (design_roots d).

(* These references connect Slang ValueSymbol declarations to their type,
   lexical scope and definition. Visibility at a use site is a separate rule. *)
Definition SymbolRefs (d : TypedDesign) (s : Symbol) : Prop :=
  Resolves (type_table d) (symbol_type s) /\
  Resolves (scope_table d) (symbol_scope s) /\
  Resolves (definition_table d) (symbol_definition s).

Definition checkSymbolRefs (d : TypedDesign) (s : Symbol) : bool :=
  resolvesb type_id_eq_dec (type_table d) (symbol_type s) &&
  resolvesb scope_id_eq_dec (scope_table d) (symbol_scope s) &&
  resolvesb definition_id_eq_dec (definition_table d) (symbol_definition s).

Definition WFTables (d : TypedDesign) : Prop :=
  UniqueKeys (type_table d) /\
  UniqueKeys (field_table d) /\
  UniqueKeys (symbol_table d) /\
  UniqueKeys (scope_table d) /\
  UniqueKeys (definition_table d) /\
  UniqueKeys (function_table d) /\
  UniqueKeys (package_table d) /\
  UniqueKeys (process_table d) /\
  UniqueKeys (port_table d) /\
  UniqueKeys (instance_table d) /\
  Forall (Resolves (instance_table d)) (roots d) /\
  Forall (fun row => SymbolRefs d (snd row)) (symbol_table d).

Definition checkTables (d : TypedDesign) : bool :=
  uniqueKeysb type_id_eq_dec (type_table d) &&
  uniqueKeysb field_id_eq_dec (field_table d) &&
  uniqueKeysb symbol_id_eq_dec (symbol_table d) &&
  uniqueKeysb scope_id_eq_dec (scope_table d) &&
  uniqueKeysb definition_id_eq_dec (definition_table d) &&
  uniqueKeysb function_id_eq_dec (function_table d) &&
  uniqueKeysb package_id_eq_dec (package_table d) &&
  uniqueKeysb process_id_eq_dec (process_table d) &&
  uniqueKeysb port_id_eq_dec (port_table d) &&
  uniqueKeysb instance_id_eq_dec (instance_table d) &&
  forallb (resolvesb instance_id_eq_dec (instance_table d)) (roots d) &&
  forallb (fun row => checkSymbolRefs d (snd row)) (symbol_table d).

Theorem checkTables_sound d : checkTables d = true -> WFTables d.
Proof.
  unfold checkTables, WFTables.
  rewrite !andb_true_iff, !uniqueKeysb_spec, !forallb_forall.
  intros [ [H R] S]. repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat split; try assumption.
  - apply Forall_forall. intros k M. specialize (R k M). now apply resolvesb_sound in R.
  - apply Forall_forall. intros row M. specialize (S row M).
    unfold checkSymbolRefs in S. rewrite !andb_true_iff in S.
    destruct S as [[T L] D]. apply resolvesb_sound in T.
    apply resolvesb_sound in L. apply resolvesb_sound in D. now repeat split.
Qed.
