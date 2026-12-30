From Stdlib Require Import List Bool.
From Cyclith.IR Require Import IR.
From Cyclith.Runtime.Cycle Require Export DesignCertificateBase.
From Cyclith.Runtime.Cycle Require Export MaskedMTrs.
From Cyclith.Runtime.Core Require Export PatchFits.
From Cyclith.Runtime.Comb Require Export FixedPoint.
From Cyclith.Runtime.Edge Require Export Preservation.
Import ListNotations.

Definition concreteMTrs_rep_n {I F : Type} `{SI : StructuredState I} `{SF : StructuredState F}
    (rt : ConcreteCycleRuntime) (n h : nat) : Result MTrs :=
  take inputs <- concreteInputs rt;
  take outputs <- concreteOutputs rt;
  Done {| mtrs_inputs := inputs; mtrs_outputs := outputs;
    mtrs_func := fun i s =>
      match @decodeState I SI i, @decodeState F SF s with
      | Some _, Some _ => match concreteCycleRun rt n h i s with
          | Done result => result | _ => (emptyTree, emptyTree) end
      | _, _ => (emptyTree, emptyTree) end |}.

Definition BoundedDesignCycle (rt : ConcreteCycleRuntime) (h : nat)
    (i s u o : HMap) : Prop :=
  exists n, concreteCycleRun rt n h i s = Done (u, o).

Lemma externalUpdate_mask rt h settled j :
  externalUpdate (concrete_design rt) (concrete_clocks rt)
    (concrete_imports rt) h settled j = None ->
  rtStates rt j = None.
Proof.
  unfold externalUpdate, rtStates, checkedStates, importedChecks, importedComb.
  destruct (concrete_imports rt j); cbn; congruence.
Qed.

Lemma edgePhase_edgeTree d external h ports settled u o :
  EdgePhase d external h ports settled = Done (u, o) ->
  edgeTree d external (List.length (instance_table d)) h
    (rootInstance d) settled = Done u.
Proof.
  unfold EdgePhase. destruct (external (rootInstance d)); [discriminate|].
  destruct (edgeTree d external (List.length (instance_table d)) h
    (rootInstance d) settled), (extractPartialOutputs ports settled);
    cbn; try discriminate. now injection 1 as <- <-.
Qed.

Lemma reachable_first {S : Type} (step : S -> Result (S * bool)) a b :
  Reachable step a b -> a = b \/ exists mid p, step a = Done (mid, p).
Proof.
  intro R. induction R as [|before after p R IH Step].
  - left; reflexivity.
  - destruct IH as [<-|H].
    + right; exists after, p; exact Step.
    + right; exact H.
Qed.

Theorem stalled_no_complete d clocks boxes h start mid p :
  Reachable (round d clocks boxes h) start mid ->
  round d clocks boxes h mid = Done (mid, p) ->
  (p = true \/ partialOutputsBound d mid = false) ->
  forall fixed, ~ Complete d clocks boxes h start fixed.
Proof.
  intros R Mid Bad fixed [RF [FF OF]].
  assert (E : mid = fixed) by (eapply concreteFixed_unique; eauto).
  subst mid. rewrite FF in Mid. inversion Mid; subst p.
  destruct Bad as [B|B]; [discriminate|congruence].
Qed.

Theorem no_step_no_complete d clocks boxes h start :
  (forall r, round d clocks boxes h start <> Done r) ->
  forall fixed, ~ Complete d clocks boxes h start fixed.
Proof.
  intros Fail fixed [R [FF _]].
  destruct (reachable_first _ _ _ R) as [<-|[mid [p Step]]].
  - exact (Fail _ FF).
  - exact (Fail _ Step).
Qed.

Section Certificate.
Context {Inputs Flops : Type} `{SI : StructuredState Inputs} `{SF : StructuredState Flops}
  (Pre : Inputs -> Flops -> Prop).

Definition HonestImports (rt : ConcreteCycleRuntime) (h : nat) : Prop :=
  concrete_imports rt (rootInstance (concrete_design rt)) = None /\
  forall n i s settled, Decodes Pre i s ->
    maskedSettle (concrete_design rt) (concrete_clocks rt)
      (concrete_imports rt) n h i s = Done settled ->
    forall j u,
      externalUpdate (concrete_design rt) (concrete_clocks rt)
        (concrete_imports rt) h settled j = Some (Done u) ->
      exists b, rtStates rt j = Some b /\ boundary_patch b u.

Definition is_module_trs (rt : ConcreteCycleRuntime) (h : nat) (m : MTrs) : Prop :=
  concreteInputs rt = Done (mtrs_inputs m) /\
  concreteOutputs rt = Done (mtrs_outputs m) /\
  (forall i s, (@decodeState Inputs SI i = None \/ @decodeState Flops SF s = None) ->
    mtrs_func m i s = (emptyTree, emptyTree)) /\
  forall i s, Decodes Pre i s -> exists u o,
    PatchFits.FlopsFit (concrete_design rt) (rtStates rt) (rootInstance (concrete_design rt)) s /\
    BoundedDesignCycle rt h i s u o /\
    PatchFits.UpdateFits (concrete_design rt) (rtStates rt) (rootInstance (concrete_design rt)) u /\
    PatchFits.UpdateFits (concrete_design rt) (rtStates rt) (rootInstance (concrete_design rt))
      (fst (mtrs_func m i s)) /\
    snd (mtrs_func m i s) = o /\
    trsT s (fst (mtrs_func m i s)) = trsT s u /\
    PatchFits.FlopsFit (concrete_design rt) (rtStates rt) (rootInstance (concrete_design rt))
      (trsT s (fst (mtrs_func m i s))).

Record CycleMTrsOf (rt : ConcreteCycleRuntime) (h : nat) (m : MTrs) : Prop := {
  certificate_imports : HonestImports rt h;
  certificate_module : is_module_trs rt h m
}.

Definition ConcreteSufficient (rt : ConcreteCycleRuntime) (n h : nat) : Prop :=
  forall i s, Decodes Pre i s ->
    PatchFits.FlopsFit (concrete_design rt) (rtStates rt) (rootInstance (concrete_design rt)) s /\
    exists u o, concreteCycleRun rt n h i s = Done (u, o).

Theorem concreteMTrs_rep_n_certified rt n h m :
  HonestImports rt h -> ConcreteSufficient rt n h ->
  @concreteMTrs_rep_n Inputs Flops SI SF rt n h = Done m ->
  CycleMTrsOf rt h m.
Proof.
  intros Honest Suff Pack. constructor; [exact Honest|].
  unfold concreteMTrs_rep_n in Pack.
  destruct (concreteInputs rt) as [ins| | | |] eqn:I; try discriminate.
  destruct (concreteOutputs rt) as [outs| | | |] eqn:O; try discriminate.
  injection Pack as <-. split; [exact I|]. split; [exact O|]. split.
  - intros i s [X|X]; cbn [mtrs_func]; rewrite X;
      destruct (@decodeState Inputs SI i); reflexivity.
  - intros i s D. destruct (Suff _ _ D) as [Fit [u [o Run]]].
    pose proof (proj1 (concreteCycleRun_exact rt n h i s (u, o)) Run)
      as [inputs [ports [InD [OutD [snap [Settle [_ [_ [Edge _]]]]]]]]].
    assert (U : PatchFits.UpdateFits (concrete_design rt) (rtStates rt)
                  (rootInstance (concrete_design rt)) u).
    { apply edgePhase_edgeTree in Edge.
      eapply edgeTree_updateFits; [| |exact Edge].
      - intro j. apply externalUpdate_mask.
      - intros j res upd Ext EQ. subst res.
        exact (proj2 Honest n i s snap D Settle j upd Ext). }
    exists u, o. split; [exact Fit|]. split.
    + exists n. exact Run.
    + destruct D as [di [ds [X [Y _]]]]. cbn [mtrs_func]. rewrite X, Y, Run.
      split; [exact U|]. split; [exact U|]. split; [reflexivity|].
      split; [reflexivity|]. exact (PatchFits.trsT_flops_fit _ _ _ _ _ Fit U).
Qed.

Theorem concrete_insufficient_budget rt n h i s :
  Decodes Pre i s ->
  (forall u o, concreteCycleRun rt n h i s <> Done (u, o)) ->
  ~ ConcreteSufficient rt n h.
Proof.
  intros D Fail Enough. destruct (Enough i s D) as [_ [u [o Run]]].
  exact (Fail u o Run).
Qed.

Theorem unsettled_no_CycleMTrsOf rt h i s start :
  Decodes Pre i s ->
  concreteMaskedInitial rt i s = Done start ->
  (forall fixed, ~ Complete (concrete_design rt) (concrete_clocks rt)
    (importedComb (concrete_imports rt)) h start fixed) ->
  forall m, ~ CycleMTrsOf rt h m.
Proof.
  intros D Init Fail m [_ [_ [_ [_ Runs]]]].
  destruct (Runs _ _ D) as [u [o [_ [[n Run] _]]]].
  apply concreteCycleRun_exact in Run
    as [inputs [ports [_ [_ [snap [Settle _]]]]]].
  unfold maskedSettle in Settle.
  change (runCapacityDesign (concrete_design rt) (concrete_clocks rt)
    (importedComb (concrete_imports rt)) n h (concreteMaskedInitial rt i s) = Done snap)
    in Settle.
  rewrite Init in Settle.
  exact (Fail snap (capacity_design_complete _ _ _ _ _ _ _ Settle)).
Qed.
End Certificate.
