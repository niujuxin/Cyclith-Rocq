From Stdlib Require Import List Lia Bool.
Require Import Cyclith.Check.Access.
From Cyclith.Activation.Exec Require Import HMap Value Operands Operators.
From Cyclith.Activation.Spec Require Import Operands Control.
From Cyclith.Activation.Masked Require Import Storage Eval Statement.
Require Import Cyclith.Runtime.Trace.SelectorConstancy.
Require Import Cyclith.Runtime.Trace.FootprintRoot.
Require Import Cyclith.Runtime.Trace.ContextFrame.
Require Import Cyclith.Runtime.Trace.ContextHeader.
Require Import Cyclith.Runtime.Trace.ContextCoverage.
Require Import Cyclith.Runtime.Trace.EachContextAlignment.
Require Import Cyclith.Runtime.Trace.StatementView.
Require Import Cyclith.Runtime.Trace.ForPlannerEntry.
Require Import Cyclith.Runtime.Trace.PlannerAttempt.
Import ListNotations.

Lemma masked_iteration_reached_snoc test body n j env k start after bs ns target :
  MaskedIterationReached test body n j env k start ->
  body start = Done (PFellThrough after, (bs, ns)) ->
  test (N.succ k) after = Done (Some target) ->
  exists m, MaskedIterationReached test body m j env (N.succ k) target.
Proof.
  intros R B T. induction R.
  - exists 2%nat. eapply masked_iteration_later; eauto. constructor. exact T.
  - destruct (IHR B T) as [m R']. exists (S m).
    eapply masked_iteration_later; eauto.
Qed.

Theorem view_loop_prefix_masked_iteration test body j env k current start :
  MaskedLoopPrefix test body j env k current ->
  test k current = Done (Some start) ->
  exists n, MaskedIterationReached test body n j env k start.
Proof.
  intros R. revert start. induction R; intros target T.
  - exists 1%nat. constructor. exact T.
  - destruct (IHR _ H) as [n Reached].
    eapply masked_iteration_reached_snoc; eauto.
Qed.

Lemma masked_repeat_context_count d owner h context (env : PartialEnv) x v count actual actualCount :
  PartialContextExtends context env ->
  contextExpr (footprintDesign d owner) context x = Done v ->
  asIndex d (exprType x) v = Done count ->
  evalDemand d owner (statementBody (runStmtPartial d owner h)) env x = Done actual ->
  asIndex d (exprType x) actual = Done actualCount ->
  actual = v /\ actualCount = count.
Proof.
  intros E Plan Count Run ActualCount.
  unfold contextExpr, footprintRunner in Plan. rewrite fp_exprAt in Plan. cbn in Plan.
  pose proof (header_expr_agreement _ _ _ _ _ _ _ _ _ E Plan Run) as ->.
  split; [reflexivity|congruence].
Qed.

Theorem view_repeat_active_alignment d owner h body count j (env : PartialEnv) k current start context :
  PartialContextExtends context env ->
  MaskedLoopPrefix (repeatTest count) (runStmtPartial d owner h body) j env k current ->
  repeatTest count k current = Done (Some start) ->
  (j <= k < count)%N /\ PartialContextExtends (stableContext context body) start.
Proof.
  intros E Prefix Test.
  destruct (view_loop_prefix_masked_iteration _ _ _ _ _ _ _ Prefix Test) as [n R].
  split.
  - exact (masked_repeat_prefix_bound _ _ _ _ _ _ _ R).
  - eapply masked_repeat_prefix_context; [|exact R].
    eapply partial_context_extends_trans_env; [apply forget_symbols_weakens|exact E].
Qed.

(* The callback is deliberately independent of the enclosing planner. It can
   lift its certified body entry into any merged repeat plan. *)
Theorem expanded_repeat_statement_entry d owner (P : Site -> PartialEnv -> Prop)
    h ann x body context (env : PartialEnv) v count :
  (exists scope, WFStmt d (InstanceOwner owner) scope (SRepeat ann x body)) ->
  PartialContextExtends context env ->
  contextExpr (footprintDesign d owner) context x = Done v ->
  asIndex d (exprType x) v = Done count ->
  P (Observe x) env ->
  (forall index actual, (index < Z.to_N count)%N ->
    PartialContextExtends (stableContext context body) actual ->
    MaskedStatementEntry d owner P h body actual) ->
  MaskedStatementEntry d owner P (S h) (SRepeat ann x body) env.
Proof.
  intros WF E Plan Count Observe Body. split; [exact WF|].
  cbn [MaskedStatementEntry]. split; [exact Observe|].
  intros actual actualCount Run ActualCount.
  destruct (masked_repeat_context_count _ _ _ _ _ _ _ _ _ _ E Plan Count Run ActualCount)
    as [-> ->].
  intros index current Prefix. split; [exact I|]. intros start Test.
  destruct (view_repeat_active_alignment _ _ _ _ _ _ _ _ _ _ _ E Prefix Test)
    as [Bound Ext]. apply (Body index start); [lia|exact Ext].
Qed.

Theorem expanded_each_statement_entry d owner (P : Site -> PartialEnv -> Prop)
    h ann scope x dims body context (env : PartialEnv) :
  (exists enclosing, WFStmt d (InstanceOwner owner) enclosing
    (SForeach ann scope x dims body)) ->
  PartialContextExtends context env ->
  avoids (iteratorSymbols dims) (mutatedSymbols body) = true ->
  P (Observe x) env ->
  (forall k planned actual, (k < visits dims)%N ->
    visit (footprintDesign d owner) dims k (stableContext context body) = Some planned ->
    PartialContextExtends planned actual -> MaskedStatementEntry d owner P h body actual) ->
  MaskedStatementEntry d owner P (S h) (SForeach ann scope x dims body) env.
Proof.
  intros WF Ext Avoid Observe Body. split; [exact WF|].
  cbn [MaskedStatementEntry]. intros k current Prefix. split; [exact I|].
  intros start Test.
  destruct (view_loop_prefix_masked_iteration _ _ _ _ _ _ _ Prefix Test) as [n R].
  destruct (masked_each_planned_iteration _ _ _ _ _ _ _ _ _ _ Ext Avoid R)
    as [planned [Plan E]].
  destruct (masked_each_prefix_visit _ _ _ _ _ _ _ _ R) as [Bound _].
  exact (Body k planned start Bound Plan E).
Qed.

Theorem expanded_each_plan_entry d owner h n allowance ann scope x dims body context (env : PartialEnv) :
  (exists enclosing, WFStmt d (InstanceOwner owner) enclosing
    (SForeach ann scope x dims body)) ->
  PartialContextExtends context env ->
  avoids (iteratorSymbols dims) (mutatedSymbols body) = true ->
  (forall k planned actual, (k < visits dims)%N ->
    visit (footprintDesign d owner) dims k (stableContext context body) = Some planned ->
    PartialContextExtends planned actual ->
    MaskedStatementEntry d owner
      (ForJoint (rawContextSites (footprintDesign d owner) n allowance planned body))
      h body actual) ->
  let safe := stableContext context (SForeach ann scope x dims body) in
  let runs := map (fun j =>
    match visit (footprintDesign d owner) dims (N.of_nat j) (stableContext context body) with
    | Some mid => rawContextSites (footprintDesign d owner) n allowance mid body
    | None => decorate safe body end) (seq 0 (N.to_nat (visits dims))) in
  MaskedStatementEntry d owner
    (ForJoint ((Observe x, [safe]) :: mergeContexts (sites body) runs))
    (S h) (SForeach ann scope x dims body) env.
Proof.
  intros WF Ext Avoid Body safe runs.
  eapply expanded_each_statement_entry; [exact WF|exact Ext|exact Avoid| |].
  - exists [safe], safe. split; [now left|]. split; [now left|].
    eapply partial_context_extends_trans_env; [apply forget_symbols_weakens|exact Ext].
  - intros k planned actual Bound Plan E.
    eapply statement_entry_mono; [|exact (Body k planned actual Bound Plan E)].
    intros site current [contexts [chosen [Member [Chosen Extended]]]].
    assert (Run : In (rawContextSites (footprintDesign d owner) n allowance planned body) runs).
    { unfold runs. apply in_map_iff. exists (N.to_nat k). split.
      - rewrite N2Nat.id, Plan. reflexivity.
      - apply in_seq. lia. }
    destruct (merge_contexts_member (sites body) runs
      (rawContextSites (footprintDesign d owner) n allowance planned body)
      site contexts chosen
      (proj1 (rawContextSites_syntax (footprintDesign d owner) n) allowance planned body)
      Run Member Chosen) as [merged [Merged InMerged]].
    exists merged, chosen. split; [now right|]. auto.
Qed.

Theorem expanded_repeat_plan_entry d owner h n allowance ann x body context (env : PartialEnv) v count :
  (exists scope, WFStmt d (InstanceOwner owner) scope (SRepeat ann x body)) ->
  PartialContextExtends context env ->
  contextExpr (footprintDesign d owner) context x = Done v ->
  asIndex d (exprType x) v = Done count ->
  (forall actual,
    PartialContextExtends (stableContext context body) actual ->
    MaskedStatementEntry d owner
      (ForJoint (rawContextSites (footprintDesign d owner) n allowance
        (stableContext context body) body)) h body actual) ->
  let safe := stableContext context (SRepeat ann x body) in
  MaskedStatementEntry d owner
    (ForJoint ((Observe x, [safe]) :: mergeContexts (sites body)
      (repeat (rawContextSites (footprintDesign d owner) n allowance safe body)
        (N.to_nat (Z.to_N count)))))
    (S h) (SRepeat ann x body) env.
Proof.
  intros WF Ext Plan Count Body safe.
  eapply expanded_repeat_statement_entry;
    [exact WF|exact Ext|exact Plan|exact Count| |].
  - exists [safe], safe. split; [now left|]. split; [now left|].
    eapply partial_context_extends_trans_env; [apply forget_symbols_weakens|exact Ext].
  - intros index actual Bound E.
    eapply statement_entry_mono; [|exact (Body actual E)].
    intros site current [contexts [chosen [Member [Chosen Extended]]]].
    assert (Positive : (0 < N.to_nat (Z.to_N count))%nat) by lia.
    destruct (repeat_plan_member (footprintDesign d owner) n allowance safe body
      (N.to_nat (Z.to_N count)) site contexts chosen Positive Member Chosen)
      as [merged [Merged InMerged]].
    exists merged, chosen. split; [now right|]. auto.
Qed.
