From Stdlib Require Import List.
Require Import Cyclith.IR.IR.
Require Export Cyclith.Runtime.Cycle.MTrs Cyclith.Runtime.Core.PatchFits.
Require Import Cyclith.Runtime.Edge.EdgeCorrectness Cyclith.Runtime.Comb.CombSettling.
Require Import Cyclith.Runtime.Comb.ConcreteComb.
Require Import Cyclith.Runtime.Comb.ExternalComb.
Require Import Cyclith.Runtime.Comb.RoundFrame.

Definition rtStates rt := checkedStates (importedChecks (concrete_imports rt)).

Definition cycleComb rt i s := typedDesignRuntime (concrete_design rt) (concrete_clocks rt)
  (importedComb (concrete_imports rt)) (concreteInitial rt i s).

Definition DesignCycle rt i s u o := exists inputs ports settled,
  concreteInputs rt = Done inputs /\ concreteOutputs rt = Done ports /\
  CombSettled (cycleComb rt i s) settled /\
  TreeFitsEtrs (concrete_design rt) (rtStates rt)
    (rootInstance (concrete_design rt)) settled /\
  exists h, IsolatedEdgePhase (concrete_design rt) (concreteExternal rt h settled)
    (localEdges (concrete_design rt)) h ports settled (Done (u,o)).

Section Certificate.
Context {Inputs Flops : Type} `{SI : StructuredState Inputs} `{SF : StructuredState Flops}.
Variable Pre : Inputs -> Flops -> Prop.

Definition Decodes i s := exists di ds,
  @decodeState Inputs SI i = Some di /\ @decodeState Flops SF s = Some ds /\ Pre di ds.

Definition HonestImports rt :=
  concrete_imports rt (rootInstance (concrete_design rt)) = None /\
  forall h i s settled, Decodes i s -> CombSettled (cycleComb rt i s) settled ->
    forall j u, concreteExternal rt h settled j = Some (Done u) ->
      exists b, rtStates rt j = Some b /\ boundary_patch b u.

Definition is_module_trs rt (m : MTrs) :=
  concreteInputs rt = Done (mtrs_inputs m) /\
  concreteOutputs rt = Done (mtrs_outputs m) /\
  (forall i s, (@decodeState Inputs SI i = None \/ @decodeState Flops SF s = None) ->
    mtrs_func m i s = (emptyTree,emptyTree)) /\
  forall i s, Decodes i s -> exists u o,
    FlopsFit (concrete_design rt) (rtStates rt) (rootInstance (concrete_design rt)) s /\
    DesignCycle rt i s u o /\
    UpdateFits (concrete_design rt) (rtStates rt) (rootInstance (concrete_design rt)) u /\
    UpdateFits (concrete_design rt) (rtStates rt) (rootInstance (concrete_design rt))
      (fst (mtrs_func m i s)) /\
    snd (mtrs_func m i s) = o /\ trsT s (fst (mtrs_func m i s)) = trsT s u /\
    FlopsFit (concrete_design rt) (rtStates rt) (rootInstance (concrete_design rt))
      (trsT s (fst (mtrs_func m i s))).

Record MTrsOf rt (m : MTrs) : Prop := {
  certificate_imports : HonestImports rt;
  certificate_module : is_module_trs rt m
}.

Definition ConcreteSufficient rt n h := forall i s, Decodes i s ->
  FlopsFit (concrete_design rt) (rtStates rt) (rootInstance (concrete_design rt)) s /\
  exists u o, concreteCycleRun rt n h i s = Done (u,o).

Lemma concreteExternal_mask rt h settled j :
  concreteExternal rt h settled j = None -> rtStates rt j = None.
Proof.
  unfold concreteExternal, rtStates, checkedStates, importedChecks, importedComb.
  destruct (concrete_imports rt j); cbn; congruence.
Qed.

Lemma concrete_cut rt : CutMatches (importedComb (concrete_imports rt)) (rtStates rt).
Proof.
  intro j. unfold rtStates, checkedStates, importedChecks, importedComb.
  destruct (concrete_imports rt j); cbn; split; congruence.
Qed.

Lemma cycle_initial_frame rt i s a : runtime_initial (cycleComb rt i s) = Done a ->
  concreteInitial rt i s = Done a /\ rtStates rt (rootInstance (concrete_design rt)) = None /\
  CycleStateFit (concrete_design rt) (concrete_clocks rt) (rtStates rt) i a /\
  TreeFitsEtrs (concrete_design rt) (rtStates rt) (rootInstance (concrete_design rt)) a.
Proof.
  intro Start.
  change ((if (uniqueInputTargets (concrete_design rt) &&
    uniqueActivePortInternals (concrete_design rt))%bool then concreteInitial rt i s
    else Invalid) = Done a) in Start.
  destruct (_ && _)%bool in Start; [|discriminate].
  split; [exact Start|]. split; [|exact (concreteInitial_sound _ _ _ _ Start)].
  apply initialCycle_checks in Start as [Root _].
  unfold rtStates, checkedStates, checkedRecognizers in *.
  destruct (importedChecks _ _); [discriminate|reflexivity].
Qed.

Theorem concreteSettled_fits rt i s settled : CombSettled (cycleComb rt i s) settled ->
  TreeFitsEtrs (concrete_design rt) (rtStates rt) (rootInstance (concrete_design rt)) settled.
Proof.
  intros [a [Start [[C _] _]]].
  destruct (cycle_initial_frame _ _ _ _ Start) as [_ [Root [_ T]]].
  exact (typed_chain_fits _ (concrete_static_valid rt) _ _ _ (concrete_cut rt) Root _ _ _ T C).
Qed.

Theorem concreteMTrs_rep_n_certified rt n height m :
  HonestImports rt -> ConcreteSufficient rt n height ->
  @concreteMTrs_rep_n Inputs Flops SI SF rt n height = Done m -> MTrsOf rt m.
Proof.
  intros Honest Suff Pack. constructor; [exact Honest|].
  unfold concreteMTrs_rep_n in Pack.
  destruct (concreteInputs rt) as [ins| | | |] eqn:I; try discriminate.
  destruct (concreteOutputs rt) as [outs| | | |] eqn:O; try discriminate.
  injection Pack as <-. split; [exact I|]. split; [exact O|]. split.
  - intros i s [X|X]; cbn [mtrs_func]; rewrite X;
      destruct (@decodeState Inputs SI i); reflexivity.
  - intros i s D. destruct (Suff _ _ D) as [Fit [u [o Run]]].
    destruct (concreteCycleRun_stages _ _ _ _ _ _ _ Run)
      as [inputs [ports [t [InD [OutD [S [Edge _]]]]]]].
    pose proof (concreteSettle_sound _ _ _ _ _ _ S) as C.
    pose proof (concreteSettled_fits _ _ _ _ C) as T.
    pose proof (EdgePhase_update_fits _ _ _ (concreteExternal_mask _ _ _)
      (proj2 Honest height i s t D C) _ _ _ _ _ Edge) as U.
    exists u,o. split; [exact Fit|]. split.
    + exists inputs,ports,t. split; [exact InD|]. split; [exact OutD|].
      split; [exact C|]. split; [exact T|]. exists height.
      apply (proj2 (concreteCycleRun_isolated _ _ _ _ _ _ _ _ _ InD OutD S T)).
      symmetry. exact Run.
    + destruct D as [di [ds [X [Y _]]]]. cbn [mtrs_func]. rewrite X,Y,Run.
      split; [exact U|]. split; [exact U|]. split; [reflexivity|].
      split; [reflexivity|]. exact (trsT_flops_fit _ _ _ _ _ Fit U).
Qed.

Theorem unsettled_no_MTrsOf rt i s : Decodes i s ->
  (forall t, ~ CombSettled (cycleComb rt i s) t) ->
  forall m, ~ MTrsOf rt m.
Proof.
  intros D Fail m [_ [_ [_ [_ Runs]]]].
  destruct (Runs _ _ D) as [u [o [_ [[xs [ys [t [_ [_ [C _]]]]]] _]]]].
  exact (Fail _ C).
Qed.

Theorem concrete_insufficient_budget rt n h i s :
  Decodes i s -> (forall u o, concreteCycleRun rt n h i s <> Done (u,o)) ->
  ~ ConcreteSufficient rt n h.
Proof.
  intros D Fail Enough. destruct (Enough i s D) as [_ [u [o Run]]]. exact (Fail u o Run).
Qed.
End Certificate.
