From Stdlib Require Import List Lia FMapPositive.
Require Import Cyclith.Check.Access.
From Cyclith.Activation.Exec Require Import HMap Value Operands.
From Cyclith.Activation.Spec Require Import Operands Control.
From Cyclith.Activation.Masked Require Import Storage Statement.
From Cyclith.Activation.Proofs Require Import Operands.
Require Import Cyclith.Runtime.Trace.SelectorConstancy.
Require Import Cyclith.Runtime.Trace.ContextFrame.
Require Import Cyclith.Runtime.Trace.ContextHeader.
Import ListNotations.

(* Joint membership is preserved by iteration merging. The positional shape
   hypothesis prevents conflating two equal syntactic sites at different
   positions, which could otherwise pair a store with the wrong contexts. *)
Lemma merge_contexts_nth shape runs index site contexts run context :
  nth_error shape index = Some site ->
  In run runs -> nth_error run index = Some (site, contexts) ->
  In context contexts ->
  exists merged, nth_error (mergeContexts shape runs) index = Some (site, merged) /\
    In context merged.
Proof.
  revert runs index site contexts run context.
  induction shape as [|head shape IH];
    intros runs [|index] site contexts run context S R P C;
    cbn in S; try discriminate.
  - inversion S; subst site. destruct run as [|[entry es] tail]; [discriminate|].
    cbn in P. inversion P; subst entry es.
    eexists. split; [reflexivity|]. apply in_flat_map.
    exists ((head, contexts) :: tail). split; [exact R|exact C].
  - cbn [mergeContexts nth_error].
    eapply (IH (map (@List.tl ContextSite) runs) index site contexts (tl run) context).
    + exact S.
    + apply in_map. exact R.
    + destruct run; [discriminate|exact P].
    + exact C.
Qed.

Lemma context_plan_joint_member shape plan index site contexts :
  forgetContexts plan = shape -> nth_error plan index = Some (site, contexts) ->
  nth_error shape index = Some site.
Proof.
  intros Shape P. unfold forgetContexts in Shape. rewrite <- Shape.
  clear Shape. revert index P. induction plan as [|[entry es] tail IH]; intros [|index] P;
    cbn in P |- *; try discriminate.
  - inversion P. reflexivity.
  - apply IH, P.
Qed.

Lemma merge_contexts_member shape runs run site contexts context :
  forgetContexts run = shape -> In run runs -> In (site, contexts) run ->
  In context contexts ->
  exists merged, In (site, merged) (mergeContexts shape runs) /\ In context merged.
Proof.
  intros Shape Run Member Context.
  apply In_nth_error in Member. destruct Member as [index At].
  pose proof (context_plan_joint_member _ _ _ _ _ Shape At) as Site.
  destruct (merge_contexts_nth _ _ _ _ _ _ _ Site Run At Context)
    as [merged [AtMerged InMerged]].
  exists merged. split; [eapply nth_error_In; exact AtMerged|exact InMerged].
Qed.

Lemma raw_context_member_lift d fuel budget env s site contexts context :
  In (site, contexts) (rawContextSites d fuel budget env s) -> In context contexts ->
  exists merged, In (site, merged) (contextSites d fuel budget env s) /\
    In context merged.
Proof.
  intros Site Context. unfold contextSites.
  eapply merge_contexts_member.
  - exact (proj1 (rawContextSites_syntax d fuel) budget env s).
  - now left.
  - exact Site.
  - exact Context.
Qed.

(* A matched raw child plan can be reused at every repeat iteration without
   requiring completion of the current child. This is the concrete context
   lookup used by the structural repeat case. *)
Lemma repeat_plan_member d fuel budget context loop count site contexts planned :
  (0 < count)%nat ->
  In (site, contexts) (rawContextSites d fuel budget context loop) ->
  In planned contexts ->
  exists merged,
    In (site, merged)
      (mergeContexts (sites loop)
        (repeat (rawContextSites d fuel budget context loop) count)) /\
    In planned merged.
Proof.
  intros Positive Site Planned.
  eapply merge_contexts_member.
  - exact (proj1 (rawContextSites_syntax d fuel) budget context loop).
  - destruct count; [lia|]. now left.
  - exact Site.
  - exact Planned.
Qed.

(* Masked prefixes do not demand any result for the current body attempt.
   In particular the body at the final node may return Missing, Invalid,
   Unsafe, or Exhausted. Only earlier bodies must have fallen through. *)
Inductive MaskedIterationReached (test : Probe) (body : Command) :
    nat -> N -> PartialEnv -> N -> PartialEnv -> Prop :=
| masked_iteration_here n j env start :
    test j env = Done (Some start) ->
    MaskedIterationReached test body (S n) j env j start
| masked_iteration_later n j env start mid bs ns k target :
    test j env = Done (Some start) ->
    body start = Done (PFellThrough mid, (bs, ns)) ->
    MaskedIterationReached test body n (N.succ j) mid k target ->
    MaskedIterationReached test body (S n) j env k target.

Lemma masked_repeat_prefix_context d owner height loop count n j (env : PartialEnv) k start context :
  PartialContextExtends (stableContext context loop) env ->
  MaskedIterationReached (repeatTest count) (runStmtPartial d owner height loop)
    n j env k start ->
  PartialContextExtends (stableContext context loop) start.
Proof.
  intros Ext Reached. revert Ext.
  induction Reached as [n j env start Test|
    n j env start mid bs ns k target Test Body Reached IH]; intro Ext.
  - unfold repeatTest in Test. destruct (N.ltb j count); inversion Test; subst; exact Ext.
  - apply IH. assert (Start : start = env).
    { unfold repeatTest in Test. destruct (N.ltb j count); inversion Test; reflexivity. }
    subst start.
    eapply partial_context_extends_trans_env.
    + intros key value H. unfold stableContext in *.
      rewrite (forget_symbols_idempotent context (mutatedSymbols loop) key). exact H.
    + eapply run_stmt_partial_frame_context; [exact Ext|exact Body].
Qed.

Lemma masked_repeat_prefix_bound count body n j env k start :
  MaskedIterationReached (repeatTest count) body n j env k start ->
  (j <= k < count)%N.
Proof.
  intro R. induction R as [n j env start T|
    n j env start mid bs ns k target T B R IH].
  - unfold repeatTest in T. destruct (N.ltb j count) eqn:L;
      [apply N.ltb_lt in L; lia|discriminate].
  - lia.
Qed.

Lemma masked_each_prefix_visit d dims body n j env k start :
  MaskedIterationReached (eachTest d dims) body n j env k start ->
  (k < visits dims)%N /\ exists before, visitPartial d dims k before = Some start.
Proof.
  intro R. induction R as [n j env start T|
    n j env start mid bs ns k target T B R IH].
  - unfold eachTest in T. destruct (N.ltb j (visits dims)) eqn:L; [|discriminate].
    apply next_done in T. destruct T as [visited [V E]].
    apply require_done in V. inversion E; subst visited.
    split; [now apply N.ltb_lt|eauto].
  - exact IH.
Qed.

Lemma for_contexts_length_bound d fuel stop step env tests :
  forContexts d fuel stop step env = Some tests ->
  (List.length tests <= S fuel)%nat.
Proof.
  revert env tests. induction fuel as [|fuel IH]; intros env tests H;
    cbn [forContexts] in H;
    destruct (contextStop d env stop) as [[|]|] eqn:T;
    try discriminate.
  - inversion H; cbn; lia.
  - destruct (progressingHeaders d env step) as [mid|]; [|discriminate].
    destruct (forContexts d fuel stop step mid) as [tail|] eqn:R; [|discriminate].
    inversion H; subst tests. specialize (IH _ _ R). cbn. lia.
  - inversion H; cbn; lia.
Qed.
