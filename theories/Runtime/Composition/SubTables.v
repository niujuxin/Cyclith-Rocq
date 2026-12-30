From Stdlib Require Import List Bool NArith.
Require Import Cyclith.IR.IR.
Require Export Cyclith.Runtime.Core.Persistence.
Require Import Cyclith.Runtime.Composition.SubTablesBase.
Require Import Cyclith.Runtime.Core.InitialBase Cyclith.Runtime.Cycle.MTrsBase.
Require Import Cyclith.Check.Core.Tables.
Require Import Cyclith.Check.Core.Expr.
Import ListNotations.

Definition persistentRowb ds dp r i s :=
  Bool.eqb (maskedFlopsKeyb ds i s)
    (maskedFlopsKeyb dp (rename_instance r i) (rename_symbol r s)) &&
  N.eqb (persistentMask ds i s)
    (persistentMask dp (rename_instance r i) (rename_symbol r s)) &&
  if maskedFlopsKeyb ds i s then
    match table_lookup symbol_id_eq_dec s (symbol_table ds),
      table_lookup symbol_id_eq_dec (rename_symbol r s) (symbol_table dp) with
    | Some a, Some b => layoutSameTypes ds dp (symbol_type a) (symbol_type b)
    | _, _ => false end
  else true.
Definition persistentBackRowb ds dp r i s :=
  persistentRowb ds dp r i (unrename_symbol r s).

Inductive TableIso (ds dp : TypedDesign) (r : StateRenaming) : InstanceId -> Prop :=
| TableIsoNode : forall i es ep,
    entry ds i = Some es -> entry dp (rename_instance r i) = Some ep ->
    (forall j, In j (selected_children es) <->
      In (rename_instance r j) (selected_children ep)) ->
    (forall j, In j (selected_children es) -> TableIso ds dp r j) ->
    (forall s a, In (s,a) (symbol_table ds) ->
      persistentRowb ds dp r i s = true) ->
    (forall s a, In (s,a) (symbol_table dp) ->
      persistentBackRowb ds dp r i s = true) ->
    TableIso ds dp r i.

Fixpoint checkTableIso ds dp r fuel i :=
  match fuel with
  | O => false
  | S n => match entry ds i, entry dp (rename_instance r i) with
    | Some es, Some ep =>
      forallb (fun j => containsInstanceb (selected_children ep) (rename_instance r j) &&
        checkTableIso ds dp r n j) (selected_children es) &&
      forallb (containsInstanceb (map (rename_instance r) (selected_children es)))
        (selected_children ep) &&
      forallb (fun row => persistentRowb ds dp r i (fst row)) (symbol_table ds) &&
      forallb (fun row => persistentBackRowb ds dp r i (fst row)) (symbol_table dp)
    | _, _ => false end
  end.

Lemma persistentRowb_sound ds dp r i s :
  persistentRowb ds dp r i s = true ->
  maskedFlopsKeyb ds i s = maskedFlopsKeyb dp (rename_instance r i) (rename_symbol r s) /\
  persistentMask ds i s = persistentMask dp (rename_instance r i) (rename_symbol r s).
Proof.
  unfold persistentRowb. rewrite !andb_true_iff.
  intros [[K M] _]. apply Bool.eqb_prop in K. apply N.eqb_eq in M. auto.
Qed.

Lemma persistentRowb_layout ds dp r i s :
  persistentRowb ds dp r i s = true -> maskedFlopsKeyb ds i s = true ->
  exists a b l, table_lookup symbol_id_eq_dec s (symbol_table ds) = Some a /\
    table_lookup symbol_id_eq_dec (rename_symbol r s) (symbol_table dp) = Some b /\
    AtLayout ds (symbol_type a) l /\ AtLayout dp (symbol_type b) l.
Proof.
  intros H K. unfold persistentRowb in H. rewrite K in H.
  repeat rewrite andb_true_iff in H. destruct H as [[_ _] H].
  destruct (table_lookup symbol_id_eq_dec s (symbol_table ds)) as [a|] eqn:A;
    [|discriminate].
  destruct (table_lookup symbol_id_eq_dec (rename_symbol r s) (symbol_table dp))
    as [b|] eqn:B; [|discriminate].
  destruct (layoutSame_sound _ _ _ _ H) as [l [LA LB]]. exists a,b,l. auto.
Qed.

Theorem checkTableIso_sound ds dp r fuel i :
  checkTableIso ds dp r fuel i = true -> TableIso ds dp r i.
Proof.
  revert i. induction fuel as [|n IH]; intros i H; [discriminate|].
  cbn [checkTableIso] in H.
  destruct (entry ds i) as [es|] eqn:ES; [|discriminate].
  destruct (entry dp (rename_instance r i)) as [ep|] eqn:EP; [|discriminate].
  repeat rewrite andb_true_iff in H. destruct H as [[[C B] F] R].
  eapply TableIsoNode; [exact ES|exact EP| | | |].
  - intro j. split; intro J.
    + pose proof (forallb_row _ _ j C J) as T.
      apply andb_true_iff in T as [T _]. now apply containsInstanceb_sound.
    + pose proof (forallb_row _ _ (rename_instance r j) B J) as T.
      apply containsInstanceb_sound in T. apply in_map_iff in T as [k [E K]].
      apply (f_equal (unrename_instance r)) in E.
      rewrite !instance_roundtrip in E. now subst k.
  - intros j J. pose proof (forallb_row _ _ j C J) as T.
    apply andb_true_iff in T as [_ T]. now apply IH.
  - intros s a A. exact (forallb_row _ _ (s,a) F A).
  - intros s a A. exact (forallb_row _ _ (s,a) R A).
Qed.

Theorem TableIso_masks ds dp r i : TableIso ds dp r i ->
  forall s a, In (s,a) (symbol_table ds) ->
  persistentMask ds i s = persistentMask dp (rename_instance r i) (rename_symbol r s).
Proof.
  intro H. inversion H; subst. intros s a A.
  eapply persistentRowb_sound. eauto.
Qed.
