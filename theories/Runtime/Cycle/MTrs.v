From Stdlib Require Import List Bool.
From Cyclith.Runtime Require Export Cycle.LegacyFragment
  Comb.Capacity Edge.EdgePhase.
From Cyclith Require Import Check.Check Activation.Proofs.Operands.
Import ListNotations.

(* The descriptor, opaque boundary and evidence of static admission are
   unchanged. A masked snapshot is an internal carrier, not a wire format. *)
Definition concreteMaskedInitial (rt : ConcreteCycleRuntime) i s :=
  initialMaskedCycle (concrete_design rt) (concrete_clocks rt)
    (cycleChecks (concrete_imports rt)) i s.
Definition maskedSettle d clocks imports n height i s :=
  runCapacityDesign d clocks (importedComb imports) n height
    (initialMaskedCycle d clocks (cycleChecks imports) i s).

(* Re-evaluate the selected opaque instance on the fixed snapshot, never
   on a sibling's edge update. The opaque state lives in the data tree. *)
Definition externalUpdate d clocks imports height settled j
    : option (Result FlopsUpdate) :=
  let boxes := importedComb imports in
  match boxes j with
  | None => None
  | Some _ => Some (
    match find (externalOccurrence j) (enumerateDrivers d clocks (selectedExternal boxes)) with
    | None => Invalid
    | Some driver => match driver_body driver with
      | ExternalDriver parent child =>
        take pair <- maskedExternalCall d clocks boxes height parent child
          (driver_path driver) settled; Done (fst pair)
      | _ => Invalid end end)
  end.
Definition runMasked d clocks imports n height i s ports :=
  take settled <- maskedSettle d clocks imports n height i s;
  EdgePhase d (externalUpdate d clocks imports height settled) height ports settled.

Definition runCycle d clocks imports n height i s : Result (FlopsUpdate * OutputsState) :=
  take ignored <- describePorts d (dataInputs d clocks (rootInstance d));
  take ports <- describePorts d (dataOutputs d (rootInstance d));
  runMasked d clocks imports n height i s ports.
Definition concreteCycleRun (rt : ConcreteCycleRuntime) :=
  runCycle (concrete_design rt) (concrete_clocks rt) (concrete_imports rt).

Definition concreteMTrs (rt : ConcreteCycleRuntime) n height : Result MTrs :=
  take inputs <- concreteInputs rt;
  take outputs <- concreteOutputs rt;
  Done {| mtrs_inputs := inputs; mtrs_outputs := outputs;
    mtrs_func := fun i s => match concreteCycleRun rt n height i s with
      | Done result => result | _ => (emptyTree,emptyTree) end |}.

Definition MaskedStages d clocks imports n h i s ports result :=
  exists snap, maskedSettle d clocks imports n h i s = Done snap /\
    partialOutputsBound d snap = true /\
    round d clocks (importedComb imports) h snap = Done (snap,false) /\
    EdgePhase d (externalUpdate d clocks imports h snap) h ports snap = Done result /\
    extractPartialOutputs ports snap = Done (snd result).
Definition DesignCycle (rt : ConcreteCycleRuntime) n h i s result :=
  exists inputs ports,
    concreteInputs rt = Done inputs /\
    concreteOutputs rt = Done ports /\
    MaskedStages (concrete_design rt) (concrete_clocks rt) (concrete_imports rt)
      n h i s ports result.

Lemma maskedStages_exact d clocks imports n h i s ports result :
  runMasked d clocks imports n h i s ports = Done result <->
  MaskedStages d clocks imports n h i s ports result.
Proof.
  unfold runMasked, MaskedStages. split.
  - intro H. apply next_done in H as [snap [S R]]. exists snap.
    assert (G : partialOutputsBound d snap = true /\
        round d clocks (importedComb imports) h snap = Done (snap,false)).
    { unfold maskedSettle, runCapacityDesign in S.
      destruct (uniqueInputTargets d && uniqueActivePortInternals d); [|discriminate].
      apply next_done in S as [start [_ Run]].
      apply settleCapacityFrom_sound in Run as [Fixed [Out _]]. auto. }
    destruct G as [O F].
    split; [exact S|]. split; [exact O|]. split; [exact F|]. split; [exact R|].
    destruct result. exact (EdgePhase_outputs_settled _ _ _ _ _ _ _ R).
  - intros [snap [S [_ [_ [R _]]]]]. now rewrite S.
Qed.
Theorem concreteCycleRun_exact rt n h i s result :
  concreteCycleRun rt n h i s = Done result <-> DesignCycle rt n h i s result.
Proof.
  unfold concreteCycleRun, runCycle, DesignCycle, concreteInputs, concreteOutputs.
  rewrite next_done. split.
  - intros [inputs [I H]]. apply next_done in H as [ports [P R]].
    exists inputs, ports. split; [exact I|]. split; [exact P|].
    now apply maskedStages_exact.
  - intros [inputs [ports [I [P M]]]]. exists inputs. split; [exact I|].
    apply next_done. exists ports. split; [exact P|].
    now apply maskedStages_exact.
Qed.
