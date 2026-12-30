From Stdlib Require Import List Bool.
Require Import Cyclith.Check.Access.
From Cyclith.Activation.Exec Require Import HMap Value Operands.
From Cyclith.Activation.Spec Require Import Control.
From Cyclith.Activation.Masked Require Import Storage StorageLaws Statement.
From Cyclith.Activation.Proofs Require Import StorageLaws Operands.
Require Import Cyclith.Runtime.Trace.SelectorConstancy.
Require Import Cyclith.Runtime.Trace.FootprintRoot.
Require Import Cyclith.Runtime.Trace.ContextFrame.
Require Import Cyclith.Runtime.Trace.ContextCoverage.
Import ListNotations.

(* Only local iterator slots are overwritten: an instance slot with the same
   symbol must still be retained. *)
Definition EachContextExtends dims context (actual : PartialEnv) :=
  forall key value, lookup context key = Some value ->
    (forall i, key = LocalSlot i -> ~ In i (iteratorSymbols dims)) ->
    lookup (partialData actual) key = Some value /\
    N.land (maskAt actual key) (fullMask value) = fullMask value.

Lemma each_visit_succeeds d dims index (actual : PartialEnv) visited context :
  visitPartial d dims index actual = Some visited ->
  exists planned, visit d dims index context = Some planned.
Proof.
  revert index actual visited context. induction dims as [|dim dims IH];
    intros index actual visited context V; cbn [visitPartial visit] in V |- *.
  - eauto.
  - destruct (iterator_symbol dim) as [i|].
    + destruct (table_lookup symbol_id_eq_dec i (symbol_table d)) as [s|];
        [|discriminate].
      destruct (packedAtb d (symbol_type s)) as [p|]; [|discriminate].
      eapply IH; exact V.
    + eapply IH; exact V.
Qed.

Lemma each_visit_partial_lookup d dims index (env visited : PartialEnv) key :
  visitPartial d dims index env = Some visited ->
  (forall i, key = LocalSlot i -> ~ In i (iteratorSymbols dims)) ->
  lookup (partialData visited) key = lookup (partialData env) key /\
  maskAt visited key = maskAt env key.
Proof.
  revert index env visited. induction dims as [|dim dims IH];
    intros index env visited V N; cbn [visitPartial] in V.
  - injection V as <-. split; reflexivity.
  - destruct (iterator_symbol dim) as [i|] eqn:I.
    + destruct (table_lookup symbol_id_eq_dec i (symbol_table d)) as [s|];
        [|discriminate].
      destruct (packedAtb d (symbol_type s)) as [p|]; [|discriminate].
      destruct (IH _ _ _ V ltac:(intros j E M; apply (N j E); unfold iteratorSymbols in *; cbn; rewrite I; now right))
        as [DL DM].
      assert (NE : LocalSlot i <> key).
      { intro E. apply (N i (eq_sym E)). unfold iteratorSymbols; cbn; rewrite I; now left. }
      unfold bindFull in DL, DM.
      rewrite bindPartial_data, lookup_other in DL by exact NE.
      rewrite maskAt_bind_other in DM by exact NE.
      split; assumption.
    + apply (IH _ _ _ V). intros j E M. apply (N j E).
      unfold iteratorSymbols in *; cbn; rewrite I; exact M.
Qed.

Lemma each_visit_context_runtime d dims index context (actual : PartialEnv) planned visited :
  EachContextExtends dims context actual ->
  visit d dims index context = Some planned ->
  visitPartial d dims index actual = Some visited ->
  PartialContextExtends planned visited.
Proof.
  revert index context actual planned visited.
  induction dims as [|dim dims IH];
    intros index context actual planned visited E P V;
    cbn [visit visitPartial] in P, V.
  - inversion P; inversion V; subst. intros key value H.
    apply (E key value H). intros i _ M. inversion M.
  - destruct (iterator_symbol dim) as [i|] eqn:I.
    + destruct (table_lookup symbol_id_eq_dec i (symbol_table d)) as [s|];
        [|discriminate].
      destruct (packedAtb d (symbol_type s)) as [p|]; [|discriminate].
      eapply IH; [|exact P|exact V].
      intros key value H N.
      assert (D : {LocalSlot i = key}+{LocalSlot i <> key})
        by (decide equality; apply symbol_id_eq_dec).
      destruct D as [<-|D].
      * rewrite lookup_bind in H. injection H as <-.
        unfold bindFull. rewrite bindPartial_data, lookup_bind, maskAt_bind_same.
        split; [reflexivity|apply N.land_diag].
      * rewrite lookup_other in H by exact D.
        unfold bindFull. rewrite bindPartial_data, lookup_other by exact D.
        rewrite maskAt_bind_other by exact D.
        apply (E key value H). intros j K M.
        unfold iteratorSymbols in M; cbn in M; rewrite I in M.
        destruct M as [J|M].
        -- subst j. apply D. symmetry. exact K.
        -- exact (N j K M).
    + eapply IH; [|exact P|exact V].
      intros key value H N. apply (E key value H).
      intros j K M. apply (N j K).
      unfold iteratorSymbols in M; cbn in M; now rewrite I in M.
Qed.

Lemma masked_each_context_prefix d owner height dims body n j (env : PartialEnv) k start context :
  EachContextExtends dims (stableContext context body) env ->
  MaskedIterationReached (eachTest d dims) (runStmtPartial d owner height body)
    n j env k start ->
  forall planned, visit d dims k (stableContext context body) = Some planned ->
    PartialContextExtends planned start.
Proof.
  intros E R. revert E.
  induction R as [n j env start T|
    n j env start mid bs ns k target T B R IH]; intros E planned P.
  - unfold eachTest in T. destruct (N.ltb j (visits dims)); [|discriminate].
    apply next_done in T. destruct T as [visited [V T]].
    apply require_done in V. inversion T; subst visited.
    eapply each_visit_context_runtime; eauto.
  - apply IH; [|exact P].
    unfold eachTest in T. destruct (N.ltb j (visits dims)); [|discriminate].
    apply next_done in T. destruct T as [visited [V T]].
    apply require_done in V. inversion T; subst visited.
    intros key value H N.
    assert (NotMut : ~ In (slotSymbol key) (mutatedSymbols body)).
    { unfold stableContext in H. rewrite forget_symbols_lookup in H.
      destruct (in_dec symbol_id_eq_dec (slotSymbol key) (mutatedSymbols body));
        [discriminate|assumption]. }
    destruct (run_stmt_partial_frame d owner height body start mid bs ns
      (slotSymbol key) B NotMut key eq_refl) as [FL FM].
    destruct (each_visit_partial_lookup _ _ _ _ _ _ V N) as [VL VM].
    rewrite FL, FM, VL, VM.
    exact (E key value H N).
Qed.

Theorem masked_each_iteration_alignment d owner height dims body context (env : PartialEnv) n k start planned :
  PartialContextExtends context env ->
  avoids (iteratorSymbols dims) (mutatedSymbols body) = true ->
  MaskedIterationReached (eachTest d dims) (runStmtPartial d owner height body)
    n 0%N env k start ->
  visit (footprintDesign d owner) dims k (stableContext context body) = Some planned ->
  PartialContextExtends planned start.
Proof.
  intros E Avoid R P. rewrite fp_visit in P.
  eapply masked_each_context_prefix; [|exact R|exact P].
  intros key value H _. apply E. eapply forget_symbols_weakens; exact H.
Qed.

Theorem masked_each_planned_iteration d owner height dims body context (env : PartialEnv) n k start :
  PartialContextExtends context env ->
  avoids (iteratorSymbols dims) (mutatedSymbols body) = true ->
  MaskedIterationReached (eachTest d dims) (runStmtPartial d owner height body)
    n 0%N env k start ->
  exists planned,
    visit (footprintDesign d owner) dims k (stableContext context body) = Some planned /\
    PartialContextExtends planned start.
Proof.
  intros E Avoid R.
  destruct (masked_each_prefix_visit _ _ _ _ _ _ _ _ R) as [_ [before V]].
  destruct (each_visit_succeeds _ _ _ _ _ (stableContext context body) V)
    as [planned P].
  exists planned. split; [now rewrite fp_visit|].
  eapply masked_each_iteration_alignment; eauto. now rewrite fp_visit.
Qed.
