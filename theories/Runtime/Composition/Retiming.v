From Stdlib Require Import List Bool.
From Cyclith Require Import IR.IR.
From Cyclith.Runtime Require Export Composition.CutSchedule Comb.FlatOrder.
From Cyclith.Runtime Require Import Cycle.ConcreteOrder Comb.NativeRounds.
Import ListNotations.

(* A witness for moving the input barrier in front of a group of output
   transfers. All three tests below concern the FLAT network and its own
   responses. In particular they never evaluate [mtrs_func]. The two
   one-barrier checks are closure tests, not reachability or equality:
   a complete fixed point can have arbitrary extra dead bindings. *)
Record NoInterleave rt i b f h P a z flat gated collapsed expanded : Prop := {
  gated_start : runtime_initial (cycleComb rt i b) = Done a;
  joint_start : runtime_initial (cycleComb (inlineVersion rt) i f) = Done z;
  joint_lfp : CombSettled (cycleComb (inlineVersion rt) i f) flat;
  causal_schedule : GatedPath rt flat h P a gated;
  collapsed_frame : Extends (importedComb (concrete_imports rt)) a collapsed;
  collapsed_calls : CallsAt rt h collapsed P;
  collapsed_closed : gatedRound rt flat h collapsed = Done (Build_Round collapsed false);
  expanded_frame : Extends (importedComb (concrete_imports (inlineVersion rt))) z expanded;
  expanded_closed : singleRound (cycleComb (inlineVersion rt) i f) h expanded =
    Done (Build_Round expanded false)
}.

Lemma gated_final rt flat h P a t : GatedPath rt flat h P a t ->
  CallsAt rt h t P /\ gatedRound rt flat h t = Done (Build_Round t false).
Proof. induction 1; auto. Qed.

Lemma native_least_frame rt i s a t u :
  runtime_initial (cycleComb rt i s) = Done a -> chain (cycleComb rt i s) a t ->
  Extends (importedComb (concrete_imports rt)) a u -> CompleteFixedPoint (cycleComb rt i s) u ->
  FlatLe t u.
Proof.
  intros A C E F. destruct (cycle_initial_frame _ _ _ _ A) as [_ [Root [Cycle Fit]]].
  exact (proj1 (typed_chain_least _ (concrete_static_valid rt) _ _ _ (concrete_cut rt)
    Root _ _ _ Cycle Fit _ _ C E F)).
Qed.

Record Retimed rt i b f h a z flat gated collapsed expanded : Prop := {
  gated_chain : chain (cycleComb rt i b) a gated;
  joint_chain : chain (cycleComb (inlineVersion rt) i f) z flat;
  gated_final_round : singleRound (cycleComb rt emptyTree emptyTree) h gated =
    Done (Build_Round gated false);
  below_collapsed : FlatLe gated collapsed;
  below_expanded : FlatLe flat expanded
}.

Theorem cut_retiming rt i b f h P a z flat gated collapsed expanded :
  Interfaces rt -> ResponseLaw rt flat h P ->
  NoInterleave rt i b f h P a z flat gated collapsed expanded ->
  Retimed rt i b f h a z flat gated collapsed expanded.
Proof.
  intros Ports Law [A Z Joint Path U Calls Closed V Fixed].
  destruct Joint as [init [Start [[C _] _]]]. assert (init=z) by congruence. subst init.
  destruct (replay_gated_path _ _ _ _ _ _ i b Ports Law Path) as [G _].
  constructor; [exact G|exact C| | |].
  - destruct (gated_final _ _ _ _ _ _ Path) as [D R].
    rewrite (gated_round rt flat h P _ _ _ Ports Law D). exact R.
  - eapply native_least_frame; [exact A|exact G|exact U|].
    apply (singleRound_sound _ h). now rewrite (gated_round rt flat h P _ _ _ Ports Law Calls).
  - eapply native_least_frame; [exact Z|exact C|exact V|].
    exact (singleRound_sound _ _ _ _ Fixed).
Qed.

Definition Crossed p a z flat gated collapsed expanded :=
  exists x y u v l r, descend p a = Some x /\ descend p z = Some y /\
    descend p gated = Some u /\ descend p flat = Some v /\
    descend p collapsed = Some l /\ descend p expanded = Some r /\
    variables x = variables y /\ variables l = variables v /\ variables r = variables u.

Lemma retimed_lookup rt i b f h a z flat gated collapsed expanded p k :
  Retimed rt i b f h a z flat gated collapsed expanded ->
  Crossed p a z flat gated collapsed expanded -> bindingAt gated p k = bindingAt flat p k.
Proof.
  intros [_ _ _ B F] [x [y [u [v [l [r [_ [_ [U [V [L [R [_ [E D]]]]]]]]]]]]]].
  specialize (B p k). specialize (F p k). unfold bindingAt in *.
  rewrite U,L in B. rewrite V,R in F. rewrite U,V. unfold enter in B,F.
  rewrite E in B. rewrite D in F. unfold enter.
  match goal with |- ?x = ?y => destruct x as [w|] eqn:X, y as [w'|] eqn:Y end;
    [symmetry; apply B|symmetry; apply B|apply F|]; reflexivity.
Qed.
