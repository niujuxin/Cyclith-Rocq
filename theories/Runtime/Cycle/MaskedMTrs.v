From Stdlib Require Import List Bool FMapPositive.
From Cyclith.Runtime Require Export Cycle.MTrs.
From Cyclith.Runtime Require Import Core.PatchFits Comb.Capacity Native.NativeMTrs.
From Cyclith Require Import Check.Check Activation.Proofs.Operands.
Import ListNotations.

(* ---- Pure masked cycle entry point (Option A bridge) ---- *)

Definition concreteMaskedCycleRun (rt : ConcreteCycleRuntime) n height i s
    : Result (FlopsUpdate * OutputsState) :=
  take ignored <- concreteInputs rt;
  take ports <- concreteOutputs rt;
  runMasked (concrete_design rt) (concrete_clocks rt) (concrete_imports rt)
    n height i s ports.

Definition concreteMaskedMTrs (rt : ConcreteCycleRuntime) n height : Result MTrs :=
  take inputs <- concreteInputs rt;
  take outputs <- concreteOutputs rt;
  Done {| mtrs_inputs := inputs; mtrs_outputs := outputs;
    mtrs_func := fun i s => match concreteMaskedCycleRun rt n height i s with
      | Done result => result | _ => (emptyTree, emptyTree) end |}.

Theorem concreteMaskedCycleRun_exact rt n h i s result :
  concreteMaskedCycleRun rt n h i s = Done result <->
  exists inputs ports,
    concreteInputs rt = Done inputs /\
    concreteOutputs rt = Done ports /\
    MaskedStages (concrete_design rt) (concrete_clocks rt) (concrete_imports rt)
      n h i s ports result.
Proof.
  unfold concreteMaskedCycleRun. rewrite next_done. split.
  - intros [inputs [I H]]. apply next_done in H as [ports [P R]].
    exists inputs, ports. split; [exact I|]. split; [exact P|].
    now apply maskedStages_exact.
  - intros [inputs [ports [I [P M]]]]. exists inputs. split; [exact I|].
    apply next_done. exists ports. split; [exact P|].
    now apply maskedStages_exact.
Qed.

Theorem concreteMaskedCycleRun_mixed_eq rt n h i s :
  concreteMaskedCycleRun rt n h i s = MTrs.concreteCycleRun rt n h i s.
Proof.
  reflexivity.
Qed.

(* ---- Masked native state checker (admitting canonical mixed symbols) ---- *)

Definition maskedFlopsComplete (d : TypedDesign) :=
  flopsCompleteWith d (PositiveMap.empty unit) (symbolMap (symbol_table d)).

Definition checkMaskedNativeState (d : TypedDesign) (s : HMap) : bool :=
  let fuel := List.length (instance_table d) in
  let j := rootInstance d in
  match assembleMaskedFlops d (fun _ => None) fuel j s with
  | Done t => snapshotIdentical s t && maskedFlopsComplete d fuel j s
  | _ => false
  end.

Lemma checkMaskedNativeState_sound d s :
  checkMaskedNativeState d s = true ->
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) s.
Proof.
  unfold checkMaskedNativeState.
  destruct (assembleMaskedFlops d (fun _ => None) (List.length (instance_table d))
    (rootInstance d) s) as [t| | | |] eqn:E; try discriminate.
  intros [Same _]%Bool.andb_true_iff.
  apply snapshotIdentical_spec in Same. subst t.
  exact (assembleMaskedFlops_sound d (fun _ => None) _ _ _ _ E).
Qed.

Lemma masked_native_state_fixed d s :
  checkMaskedNativeState d s = true ->
  assembleMaskedFlops d (fun _ => None) (List.length (instance_table d))
    (rootInstance d) s = Done s.
Proof.
  unfold checkMaskedNativeState.
  destruct (assembleMaskedFlops d (fun _ => None) (List.length (instance_table d))
    (rootInstance d) s) as [t| | | |]; try discriminate.
  rewrite andb_true_iff, snapshotIdentical_spec. now intros [-> _].
Qed.
