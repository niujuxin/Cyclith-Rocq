From Stdlib Require Import List String.
Require Import Cyclith.Runtime.Cycle.MTrs.
Require Import Cyclith.Runtime.Native.NativeMTrs.
From Cyclith.Runtime Require Import Composition.Composition Composition.InputPacking
  Composition.TrieGrowth Composition.EdgeAssembly.
From Cyclith.Runtime Require Import Cycle.DesignCertificate Cycle.ConcreteOrder
  Comb.NativeRounds Cycle.NativeConvergence Cycle.CycleUnique Comb.RoundFrame Comb.DirectEval
  Comb.CombOriginComplete Comb.OutputPublication.
Require Import Cyclith.Runtime.Comb.ExternalComb.
Require Import Cyclith.Runtime.Comb.CombSettling.
Require Import Cyclith.Runtime.Comb.ConcreteComb.
Require Import Cyclith.Activation.Exec.SzBits.
Require Import Cyclith.Check.Check.
Require Import CyclithTests.Check.StaticCheck.
Require Import CyclithTests.Runtime.StatePatch.
Require Import CyclithTests.Runtime.TypedComb.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Check MTrsOf.
Fail Check MTrs_rep_n.
Check SubIso.
Check SubDesignCorrespondence.

Definition copyDesign := design [] [wireTo 4 1].
Lemma copyValid : StaticValid copyDesign.
Proof. apply checkDesign_sound. vm_compute. reflexivity. Qed.
Definition copyRuntime : ConcreteCycleRuntime.
Proof.
  refine {| concrete_design := copyDesign; concrete_static_valid := copyValid;
    concrete_clocks := []; concrete_imports := fun _ => None |}.
  left. split; reflexivity.
Defined.
Definition copyInput := leaf (symbolKey (SymId 1)) 1.
Definition copyOutput := leaf (symbolKey (SymId 4)) 1.
Example concrete_cycle_output :
  concreteCycleRun copyRuntime 3 10 copyInput emptyTree =
    Done (emptyTree, copyOutput).
Proof. vm_compute. reflexivity. Qed.
Example concrete_cycle_short_budget :
  concreteCycleRun copyRuntime 1 10 copyInput emptyTree = Exhausted.
Proof. vm_compute. reflexivity. Qed.
Example concrete_cycle_missing_input :
  concreteCycleRun copyRuntime 3 10 emptyTree emptyTree = Missing.
Proof. vm_compute. reflexivity. Qed.
Example concrete_cycle_rejects_unknown_input :
  concreteCycleRun copyRuntime 3 10 (leaf 99%positive 1) emptyTree = Invalid.
Proof. vm_compute. reflexivity. Qed.
Example concrete_cycle_rejects_input_in_flops :
  concreteCycleRun copyRuntime 3 10 emptyTree copyInput = Invalid.
Proof. vm_compute. reflexivity. Qed.

Example concrete_cycle_settled :
  exists settled,
    CombSettled (typedDesignRuntime copyDesign [] (importedComb (concrete_imports copyRuntime))
      (concreteInitial copyRuntime copyInput emptyTree)) settled.
Proof.
  eexists.
  apply (concreteSettle_sound copyRuntime 3 10 copyInput emptyTree).
  vm_compute. reflexivity.
Qed.

(* Completeness follows from the settled contract, without an independent
   outputsBound premise or a successful edge-phase observation. *)
Example concrete_settled_extracts i s settled ports :
  CombSettled (typedDesignRuntime copyDesign [] (importedComb (concrete_imports copyRuntime))
    (concreteInitial copyRuntime i s)) settled ->
  concreteOutputs copyRuntime = Done ports ->
  exists outputs, extractOutputs ports settled = Done outputs.
Proof. exact (concreteSettled_outputs_complete copyRuntime i s settled ports). Qed.

Example concrete_success_extracts n height i s settled ports :
  concreteSettle copyRuntime n height i s = Done settled ->
  concreteOutputs copyRuntime = Done ports ->
  exists outputs, extractOutputs ports settled = Done outputs.
Proof. exact (concreteSettle_outputs_complete copyRuntime n height i s settled ports). Qed.

Example concrete_reference_uses_design_ports :
  match @concreteMTrs_rep_n HMap HMap rawStructuredState rawStructuredState
    copyRuntime 3 10 with
  | Done m => List.length (mtrs_inputs m) = 2 /\
      List.length (mtrs_outputs m) = 1 /\
      mtrs_func m copyInput emptyTree = (emptyTree,copyOutput)
  | _ => False end.
Proof. vm_compute. repeat split. Qed.
Example concrete_reference_failure_fallback :
  match @concreteMTrs_rep_n HMap HMap rawStructuredState rawStructuredState
    copyRuntime 1 10 with
  | Done m => mtrs_func m copyInput emptyTree = (emptyTree,emptyTree)
  | _ => False end.
Proof. vm_compute. reflexivity. Qed.

(* Native descriptor conversion preserves the child's own IDs and function. *)
Definition adapterMTrs := Build_MTrs [] [] (fun _ s => (s,emptyTree)).
Example adapter_preserves_patch :
  comb_step (combExternalOf adapterMTrs) emptyTree nestedOld =
    (nestedOld,emptyTree).
Proof. reflexivity. Qed.

Definition acceptingState : CheckedBoundary.
Proof.
  refine {| checked_boundary := {| boundary_state := fun _ => True;
    boundary_patch := fun _ => True;
    boundary_preserves := fun _ _ _ _ => I |}; check_state := fun _ => true |};
    intros; exact I.
Defined.
Definition rootImportRuntime : ConcreteCycleRuntime :=
  {| concrete_design := copyDesign; concrete_static_valid := copyValid;
     concrete_clocks := []; concrete_clock_domain := concrete_clock_domain copyRuntime;
     concrete_imports := fun j => if instance_id_eq_dec j (InstId 0)
       then Some (Build_CycleImport adapterMTrs acceptingState) else None |}.
Example imported_root_cannot_bypass_execution :
  concreteCycleRun rootImportRuntime 3 10 copyInput emptyTree = Invalid.
Proof. vm_compute. reflexivity. Qed.
Example absent_external_has_no_edge_hook :
  concreteExternal copyRuntime 10 emptyTree (InstId 99) = None.
Proof. reflexivity. Qed.
Example imported_root_has_no_child_occurrence :
  concreteExternal rootImportRuntime 10 emptyTree (InstId 0) = Some Invalid.
Proof. vm_compute. reflexivity. Qed.

Definition opaqueDesign := Build_TypedDesign types [] (vars ++ syms2)
  [scope 0 vars;scope 2 syms2] (definition_table fixture) [] [] [] (ports ++ pins2)
  [inst 0 None vars ports [] [] [InstId 2];
   inst 2 (Some (InstId 0)) syms2 pins2
     [connect 11 (InputValue (readBit 1));
      connect 12 (OutputValue (dest 4) (ChildResult bitT))]
     [wireTo 12 11] []] (design_roots fixture).
Lemma opaqueValid : StaticValid opaqueDesign.
Proof. apply checkDesign_sound. vm_compute. reflexivity. Qed.
Definition patchBox := Build_MTrs
  [Build_PortDescriptor "p" externalBitLayout (SymId 70)]
  [Build_PortDescriptor "p" externalBitLayout (SymId 71)]
  (fun inputs old => (leaf 99%positive 1, snd (comb_step identityBox inputs old))).
Definition opaqueRuntime : ConcreteCycleRuntime.
Proof.
  refine {| concrete_design := opaqueDesign; concrete_static_valid := opaqueValid;
    concrete_clocks := []; concrete_imports := fun j =>
      if instance_id_eq_dec j (InstId 2)
      then Some (Build_CycleImport patchBox acceptingState) else None |}.
  left. split; reflexivity.
Defined.
Definition opaqueOld := install emptyTree (InstId 2) nestedOld.
Example concrete_external_cycle_keeps_patch_separate :
  concreteCycleRun opaqueRuntime 3 10 copyInput opaqueOld =
    Done (install emptyTree (InstId 2) (leaf 99%positive 1),copyOutput).
Proof. vm_compute. reflexivity. Qed.
Example concrete_external_missing_old_child :
  concreteCycleRun opaqueRuntime 3 10 copyInput emptyTree = Invalid.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions concreteInitial_sound.
Print Assumptions outputsBound_described.
Print Assumptions concreteOutputs_bound.
Print Assumptions runConcrete_entry_equivalent.
Print Assumptions runConcrete_runtime_equivalent.
Print Assumptions concreteSettle_sound.
Print Assumptions concreteSettled_outputs_complete.
Print Assumptions concreteSettle_outputs_complete.
Print Assumptions concreteSettle_initial.
Print Assumptions concreteExternal_domain.
Print Assumptions concreteCycleRun_stages.
Print Assumptions concreteCycleRun_isolated.
Print Assumptions initial_enumeration_exact.
Print Assumptions mergeEffects_permutation.
Print Assumptions concreteRound_permutation.
Print Assumptions finiteEval_nativeExpression.
Print Assumptions native_round_exact.
Print Assumptions native_round_deterministic.
Print Assumptions native_combSettled_unique.
Print Assumptions native_finite_stalled_missing_no_combSettled.
Print Assumptions native_unsafe_no_step.
Print Assumptions typed_chain_fits.
Print Assumptions driver_root_publication_transport.
Print Assumptions typed_round_opaque.
Print Assumptions typed_chain_increasing.
Print Assumptions typed_round_monotone.
Print Assumptions typed_chain_least.
Print Assumptions concreteSettled_least.
Print Assumptions concreteSettle_exact.
Print Assumptions DesignCycle_deterministic.
Print Assumptions DesignCycle_exact.
Print Assumptions concreteMTrs_rep_n_certified.
Print Assumptions concrete_insufficient_budget.
Print Assumptions unsettled_no_MTrsOf.
Print Assumptions checkTableIso_sound.
Print Assumptions projectState_identity.
Print Assumptions projectState_trsT_path.
Print Assumptions SubIso_total.
Print Assumptions SubIso_leaf.
Print Assumptions SubIso_child.
Print Assumptions SubIso_identity.
Print Assumptions SubIso_projection.
Print Assumptions SubIso_trsT.
Print Assumptions FlatAt_unique.
Print Assumptions IsolatedCycle_deterministic.
Print Assumptions flat_edge_unique.
Print Assumptions rekeyInputs_ports_equal.
Print Assumptions externalOutput_ports_equal.
Print Assumptions projected_correspondence.
Print Assumptions imported_correspondence.
Print Assumptions certified_replacement.
Print Assumptions checkExtends_sound.
Print Assumptions chain_node_equal.
Print Assumptions replay_gated_path.
Print Assumptions cut_retiming.
Print Assumptions retimed_lookup.
Print Assumptions flat_call_replacement.
Print Assumptions certified_responses.
Print Assumptions certified_cut_update.
Print Assumptions edge_assembly.
Print Assumptions edgeTree_cut_replace.
Print Assumptions splice_frame.
Print Assumptions composition_settled.
Print Assumptions blackbox_cycle.
Print Assumptions blackbox_outputs_and_state.
Print Assumptions blackbox_cycles.
Print Assumptions blackbox_trace.
Print Assumptions checkCycleClocksAt_sound.
Print Assumptions checkCycleClocks_sound.
Print Assumptions bitsCodec.
Print Assumptions unpackVector_packVector.
Print Assumptions arrayCodec.
Print Assumptions readField_pack.
Print Assumptions readChild_encode.
Print Assumptions checkedMTrs.
Print Assumptions checkNativeState_sound.
Print Assumptions nativeBoundary.
Print Assumptions mtrsStep_equation.
Print Assumptions mtrsRun_app.
Print Assumptions writtenMap_exact.
Print Assumptions combWrittenMap_exact.
Print Assumptions edgeWrittenMap_exact.
Print Assumptions symbolMap_lookup.
Print Assumptions flopsKeyb_scan_eq.
Print Assumptions routeALocalb_scan_eq.
Print Assumptions initial_forallb_ext.
Print Assumptions flopsKeyb_sound.
Print Assumptions routeALocalb_sound.
Print Assumptions routeAEligibleb_sound.
Print Assumptions assembleFlops_sound.
Print Assumptions initialCycle_sound.
