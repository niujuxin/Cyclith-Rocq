From Stdlib Require Import List Lia Bool.
Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Check.Access.
From Cyclith.Activation.Exec Require Import HMap Value Operands.
From Cyclith.Activation.Spec Require Import Operands Control.
From Cyclith.Activation.Masked Require Import Storage Eval Control Statement.
Require Import Cyclith.Runtime.Trace.SelectorConstancy.
Require Import Cyclith.Runtime.Trace.ContextFrame.
Require Import Cyclith.Runtime.Trace.ContextHeader.
Require Import Cyclith.Runtime.Trace.ContextCoverage.
Require Import Cyclith.Runtime.Trace.ForContextAlignment.
Require Import Cyclith.Runtime.Trace.StatementView.
Import ListNotations.

(* Independent of the planner-soundness mutual induction. *)
Definition ForJoint (plan : list ContextSite) (site : Site) (actual : PartialEnv) :=
  exists contexts planned, In (site, contexts) plan /\
    In planned contexts /\ PartialContextExtends planned actual.

Lemma for_test_prefix_snoc test body n j env k current start after bs ns :
  ForTestPrefix test body n j env k current ->
  test k current = Done (Some start) ->
  body start = Done (PFellThrough after, (bs, ns)) ->
  ForTestPrefix test body (S n) j env (N.succ k) after.
Proof.
  intros Prefix Test Body. induction Prefix.
  - eapply for_test_later; [exact Test|exact Body|constructor].
  - eapply for_test_later; eauto.
Qed.

Lemma view_loop_for_test_prefix test body j env k current :
  MaskedLoopPrefix test body j env k current ->
  exists n, ForTestPrefix test body n j env k current.
Proof.
  intro Prefix. induction Prefix.
  - exists 0. constructor.
  - destruct IHPrefix as [n Masked]. exists (S n).
    eapply for_test_prefix_snoc; eauto.
Qed.

(* All callbacks concern attempted entries. In particular the step callback
   receives the environment AFTER the body, not the test environment. *)
Theorem expanded_for_entry d owner scope ann loopScope init stop steps loop
    context (env : PartialEnv) start tests fuel height (P : Site -> PartialEnv -> Prop) :
  WF d -> WFStmt d (InstanceOwner owner) scope
    (SFor ann loopScope init stop steps loop) ->
  PartialContextExtends context env ->
  avoids (headerSymbols init ++ headerSymbols steps) (mutatedSymbols loop) = true ->
  noEarlyReturn loop = true ->
  contextHeaders (footprintDesign d owner) (stableContext context loop) init = Some start ->
  forContexts (footprintDesign d owner) fuel stop steps start = Some tests ->
  MaskedSeqEntry (runStmtPartial d owner height) (MaskedStatementEntry d owner P height) init env ->
  (forall planned actual, In planned tests -> PartialContextExtends planned actual ->
    forall site, In site (optSite stop) -> P site actual) ->
  (forall planned actual,
    In planned (firstn (Nat.pred (length tests)) tests) ->
    PartialContextExtends planned actual -> MaskedStatementEntry d owner P height loop actual) ->
  (forall planned actual,
    In planned (firstn (Nat.pred (length tests)) tests) ->
    PartialContextExtends planned actual ->
    MaskedSeqEntry (runStmtPartial d owner height) (MaskedStatementEntry d owner P height) steps actual) ->
  MaskedStatementEntry d owner P (S height)
    (SFor ann loopScope init stop steps loop) env.
Proof.
  intros W F Ext Avoid Return Init Plan Initial TestEntry BodyEntry StepEntry.
  split; [now exists scope|]. cbn [MaskedStatementEntry]. split; [exact Initial|].
  intros initial initBs initNs Run k actual Prefix.
  destruct (view_loop_for_test_prefix _ _ _ _ _ _ Prefix) as [n Masked].
  split.
  - destruct (masked_for_test_alignment _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      W F Ext Avoid Return Init Plan Run Masked) as [planned [At E]].
    apply (TestEntry planned actual); [eapply nth_error_In; exact At|exact E].
  - intros reached Test.
    assert (Iteration : ForIterationPrefix
      (forTest d owner (statementBody (runStmtPartial d owner height)) stop)
      (followedBy (runStmtPartial d owner height loop) (runSeq (runStmtPartial d owner height) steps))
      (S n) 0%N initial k reached).
    { clear -Masked Test. induction Masked.
      - constructor. exact Test.
      - eapply for_prefix_later; eauto. }
    destruct (masked_for_iteration_alignment _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      W F Ext Avoid Return Init Plan Run Iteration) as [planned [At E]].
    assert (Member : In planned (firstn (Nat.pred (length tests)) tests))
      by (eapply nth_error_In; exact At).
    split; [exact (BodyEntry planned reached Member E)|].
    intros after bs' ns' Body. apply (StepEntry planned after Member).
    eapply alignment_body_frame; [|exact E|exact Body].
    assert (AllAvoid : ContextAvoids (mutatedSymbols loop) start).
    { eapply alignment_headers_avoids; [apply alignment_stable_avoids| |exact Init].
      intros i I. eapply alignment_avoids_member; [exact Avoid|].
      apply in_or_app. now left. }
    (* Avoidance is invariant along the planner's header trace. *)
    assert (Disjoint : forall i, In i (headerSymbols steps) ->
      ~ In i (mutatedSymbols loop)).
    { intros i I. eapply alignment_avoids_member; [exact Avoid|].
      apply in_or_app. now right. }
    assert (All : forall target, In target tests ->
      ContextAvoids (mutatedSymbols loop) target).
    { clear -Plan AllAvoid Disjoint.
      revert start tests AllAvoid Plan. induction fuel as [|fuel IH];
        intros start tests A Plan target Member;
        cbn [forContexts] in Plan;
        destruct (contextStop _ start stop) as [[|]|] eqn:T; try discriminate.
      - injection Plan as <-. destruct Member as [<-|[]]. exact A.
      - destruct (progressingHeaders _ start steps) as [next|] eqn:H; [|discriminate].
        destruct (forContexts _ fuel stop steps next) as [tail|] eqn:R; [|discriminate].
        injection Plan as <-. destruct Member as [<-|Member]; [exact A|].
        eapply IH; [|exact R|exact Member].
        eapply alignment_headers_avoids; [exact A|exact Disjoint|].
        apply progressing_headers_context_headers in H. exact H.
      - injection Plan as <-. destruct Member as [<-|[]]. exact A. }
    apply All. rewrite <- (firstn_skipn (Nat.pred (length tests)) tests). apply in_or_app. now left.
Qed.

Lemma for_joint_incl a b : incl a b -> forall site actual,
  ForJoint a site actual -> ForJoint b site actual.
Proof.
  intros Sub site actual [contexts [planned [Member Rest]]].
  exists contexts, planned. split; [apply Sub, Member|exact Rest].
Qed.

Lemma for_joint_merge shape runs run :
  forgetContexts run = shape -> In run runs ->
  forall site actual, ForJoint run site actual ->
    ForJoint (mergeContexts shape runs) site actual.
Proof.
  intros Shape Run site actual [contexts [planned [Member [Inside Ext]]]].
  destruct (merge_contexts_member _ _ _ _ _ _ Shape Run Member Inside)
    as [merged [Merged InsideMerged]].
  exists merged, planned. auto.
Qed.

(* The exact successful SFor expansion, without any dependency on the
   planner-soundness mutual recursion. allowance is intentionally arbitrary. *)
Definition expandedForPlan canonical n allowance context init stop steps body tests :=
  let active := firstn (Nat.pred (length tests)) tests in
  contextSeqSites canonical n allowance (stableContext context body) init ++
  map (fun site => (site, tests)) (optSite stop) ++
  mergeContexts (seqSites steps)
    (map (fun mid => contextSeqSites canonical n allowance mid steps) active) ++
  mergeContexts (sites body)
    (map (fun mid => rawContextSites canonical n allowance mid body) active).

Theorem expanded_for_plan_entry d owner scope ann loopScope init stop steps body
    context (env : PartialEnv) start tests fuel n allowance h
    (Mono : forall (P Q : Site -> PartialEnv -> Prop) height stmt actual,
      (forall site actual, P site actual -> Q site actual) ->
      MaskedStatementEntry d owner P height stmt actual ->
      MaskedStatementEntry d owner Q height stmt actual)
    (StmtCallback : forall ctx actual scope stmt,
      WFStmt d (InstanceOwner owner) scope stmt -> PartialContextExtends ctx actual ->
      MaskedStatementEntry d owner
        (ForJoint (rawContextSites (footprintDesign d owner) n allowance ctx stmt)) h stmt actual)
    (SeqCallback : forall ctx actual scope mode xs,
      WFSeq d (InstanceOwner owner) scope mode xs -> PartialContextExtends ctx actual ->
      MaskedSeqEntry (runStmtPartial d owner h)
        (MaskedStatementEntry d owner
          (ForJoint (contextSeqSites (footprintDesign d owner) n allowance ctx xs)) h) xs actual) :
  WF d -> WFStmt d (InstanceOwner owner) scope
    (SFor ann loopScope init stop steps body) ->
  PartialContextExtends context env ->
  avoids (headerSymbols init ++ headerSymbols steps) (mutatedSymbols body) = true ->
  noEarlyReturn body = true ->
  contextHeaders (footprintDesign d owner) (stableContext context body) init = Some start ->
  forContexts (footprintDesign d owner) fuel stop steps start = Some tests ->
  MaskedStatementEntry d owner
    (ForJoint (expandedForPlan (footprintDesign d owner) n allowance
      context init stop steps body tests)) (S h)
    (SFor ann loopScope init stop steps body) env.
Proof.
  intros W F Ext Avoid Return Init Plan.
  assert (Fields := F). cbn [WFStmt] in Fields.
  destruct Fields as [_ [FI [_ [FS FB]]]].
  eapply expanded_for_entry;
    [exact W|exact F|exact Ext|exact Avoid|exact Return|exact Init|exact Plan| | | |].
  - intros stmt tail actual Prefix.
    eapply Mono; [|eapply (SeqCallback (stableContext context body) env loopScope
      (Some true) init FI); [|exact Prefix]].
    + apply for_joint_incl. unfold expandedForPlan.
      intros pair Member. apply in_or_app. now left.
    + eapply partial_context_extends_trans_env; [apply forget_symbols_weakens|exact Ext].
  - intros planned actual Member E site Site.
    exists tests, planned. split; [|auto].
    unfold expandedForPlan. apply in_or_app. right.
    apply in_or_app. left. apply in_map_iff. exists site. auto.
  - intros planned actual Member E.
    eapply Mono; [|exact (StmtCallback planned actual loopScope body FB E)].
    intros site reached Joint. apply for_joint_incl with
      (a := mergeContexts (sites body)
        (map (fun mid => rawContextSites (footprintDesign d owner) n allowance mid body)
          (firstn (Nat.pred (length tests)) tests))).
    + unfold expandedForPlan. intros pair Inside.
      apply in_or_app. right. apply in_or_app. right. apply in_or_app. now right.
    + eapply for_joint_merge; [|apply in_map; exact Member|exact Joint].
      exact (proj1 (rawContextSites_syntax (footprintDesign d owner) n)
        allowance planned body).
  - intros planned actual Member E stmt tail reached Prefix.
    eapply Mono; [|exact (SeqCallback planned actual loopScope (Some false) steps FS E
      stmt tail reached Prefix)].
    intros site target Joint. apply for_joint_incl with
      (a := mergeContexts (seqSites steps)
        (map (fun mid => contextSeqSites (footprintDesign d owner) n allowance mid steps)
          (firstn (Nat.pred (length tests)) tests))).
    + unfold expandedForPlan. intros pair Inside.
      apply in_or_app. right. apply in_or_app. right. apply in_or_app. now left.
    + eapply for_joint_merge; [|apply in_map; exact Member|exact Joint].
      exact (proj1 (proj2 (rawContextSites_syntax (footprintDesign d owner) n))
        allowance planned steps).
Qed.
