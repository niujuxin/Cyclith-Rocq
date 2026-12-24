From Stdlib Require Import List FMapPositive.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Check.
Require Import Cyclith.Activation.Exec.SzBits.
Require Import Cyclith.Runtime.Core.Result Cyclith.Runtime.Core.Patch.
Require Import Cyclith.Runtime.Core.Initial Cyclith.Runtime.Core.ModuleTrs.
Require CyclithTests.IR.Structure CyclithTests.Check.Hierarchy.
Require CyclithTests.Check.StaticCheck.
Import ListNotations.

Definition bitValue (b : Z) := VBits (Build_SzBits 1%positive (bits.of_Z 1 b)).
Definition leaf (k : positive) (b : Z) :=
  Node (PositiveMap.add k (bitValue b) (PositiveMap.empty Value))
    (PositiveMap.empty HMap).
Definition nestedOld := install (leaf 1%positive 1) (InstId 7)
  (install (leaf 1%positive 0) (InstId 8) (leaf 2%positive 1)).
Definition nestedPatch := install emptyTree (InstId 7)
  (install emptyTree (InstId 8) (leaf 3%positive 0)).

Example nested_patch_merge :
  trsT (Node (PositiveMap.empty Value) (PositiveMap.empty HMap))
       (Node (PositiveMap.add 9%positive (bitValue 1) (PositiveMap.empty Value))
             (PositiveMap.empty HMap)) =
  Node (PositiveMap.add 9%positive (bitValue 1) (PositiveMap.empty Value))
       (PositiveMap.empty HMap).
Proof. vm_compute. reflexivity. Qed.

(* Two nested blackbox slots: a deep sparse update preserves both the
   sibling leaf and each ancestor's unmentioned local bindings. *)
Example nested_sparse_keeps_old :
  option_map (fun t => PositiveMap.find 2%positive (variables t))
    (descend [InstId 7; InstId 8] (trsT nestedOld nestedPatch)) =
  Some (Some (bitValue 1)).
Proof. vm_compute. reflexivity. Qed.
Example nested_sparse_adds_new :
  option_map (fun t => PositiveMap.find 3%positive (variables t))
    (descend [InstId 7; InstId 8] (trsT nestedOld nestedPatch)) =
  Some (Some (bitValue 0)).
Proof. vm_compute. reflexivity. Qed.
Example nested_sparse_keeps_ancestor :
  option_map (fun t => PositiveMap.find 1%positive (variables t))
    (child (trsT nestedOld nestedPatch) (InstId 7)) = Some (Some (bitValue 0)).
Proof. vm_compute. reflexivity. Qed.

Example every_error_checked :
  aggregate [@Missing nat; Unsafe; Done 3; Exhausted; Invalid] = Invalid.
Proof. reflexivity. Qed.

Definition noExternal : InstanceId -> option (HMap -> bool) := fun _ => None.
Definition fixture := CyclithTests.IR.Structure.pass_core.
Definition dataInput := leaf (symbolKey (SymId 0)) 1.

Example initial_missing_stays_missing :
  option_map (fun h => PositiveMap.find (symbolKey (SymId 0)) (variables h))
    (match initialCycle fixture [] noExternal emptyTree emptyTree with
     | Done h => Some h | _ => None end) = Some None.
Proof. vm_compute. reflexivity. Qed.

Example initial_input_present :
  option_map (fun h => PositiveMap.find (symbolKey (SymId 0)) (variables h))
    (match initialCycle fixture [] noExternal dataInput emptyTree with
     | Done h => Some h | _ => None end) = Some (Some (bitValue 1)).
Proof. vm_compute. reflexivity. Qed.

Example initial_rejects_clock :
  initialCycle fixture [SymId 0] noExternal dataInput emptyTree = Invalid.
Proof. vm_compute. reflexivity. Qed.
Example initial_rejects_input_in_flops :
  initialCycle fixture [] noExternal emptyTree dataInput = Invalid.
Proof. vm_compute. reflexivity. Qed.
Example initial_rejects_overlap :
  initialCycle fixture [] noExternal dataInput dataInput = Invalid.
Proof. vm_compute. reflexivity. Qed.
Example initial_rejects_unknown_key :
  initialCycle fixture [] noExternal (leaf 99%positive 1) emptyTree = Invalid.
Proof. vm_compute. reflexivity. Qed.
Example initial_rejects_input_child :
  initialCycle fixture [] noExternal (install emptyTree (InstId 9) emptyTree) emptyTree = Invalid.
Proof. vm_compute. reflexivity. Qed.
Example initial_rejects_wrong_layout :
  initialCycle fixture [] noExternal
    (Node (PositiveMap.add (symbolKey (SymId 0)) (VArray [])
      (PositiveMap.empty Value)) (PositiveMap.empty HMap)) emptyTree = Invalid.
Proof. vm_compute. reflexivity. Qed.
Example opaque_state_uses_callee_ids :
  assembleFlops fixture (fun _ => Some (fun _ => true)) 0 (InstId 99) nestedOld = Done nestedOld.
Proof. reflexivity. Qed.
Example opaque_invalid_rejected :
  assembleFlops fixture (fun _ => Some (fun _ => false)) 0 (InstId 99) nestedOld = Invalid.
Proof. reflexivity. Qed.

Definition parentFixture := CyclithTests.Check.Hierarchy.tree
  [CyclithTests.Check.Hierarchy.parentNode;
   CyclithTests.Check.Hierarchy.child]
  CyclithTests.Check.Hierarchy.pairScopes.
Definition opaqueChild i := if instance_id_eq_dec i (InstId 1)
  then Some (fun _ : HMap => true) else None.
Example absent_opaque_child_rejected :
  initialCycle parentFixture [] opaqueChild emptyTree emptyTree = Invalid.
Proof. vm_compute. reflexivity. Qed.
Example opaque_child_mounted_verbatim :
  option_map (fun h => child h (InstId 1))
    (match initialCycle parentFixture [] opaqueChild emptyTree
      (install emptyTree (InstId 1) nestedOld) with
     | Done h => Some h | _ => None end) = Some (Some nestedOld).
Proof. vm_compute. reflexivity. Qed.
Example absent_inline_child_gets_empty_skeleton :
  initialCycle parentFixture [] noExternal emptyTree emptyTree =
    Done (install emptyTree (InstId 1) emptyTree).
Proof. vm_compute. reflexivity. Qed.

Module RouteAExamples.
Import CyclithTests.Check.StaticCheck.

Definition mixed := design [writer] [wireTo 2 1].
Example empty_flops_cannot_hide_mixed_driver :
  initialCycle mixed [] noExternal emptyTree emptyTree = Invalid.
Proof. vm_compute. reflexivity. Qed.

(* Disjoint bits still share one symbol: whole-cycle isolation rejects this even though
   the static checker permits the nonoverlapping drivers. *)
Definition splitDriver := design [edge 0 writeSlice] [drive (slice 1)].
Example static_check_keeps_disjoint_driver_semantics : checkDesign splitDriver = Ok.
Proof. vm_compute. reflexivity. Qed.
Example route_a_rejects_disjoint_bits_with_empty_flops :
  initialCycle splitDriver [] noExternal emptyTree emptyTree = Invalid.
Proof. vm_compute. reflexivity. Qed.

Definition childWriter := proc 1 0 AlwaysFF (trigger 0 Rising) (put 2 (readBit 1)).
Definition mixedChild := Build_TypedDesign types [] vars
  CyclithTests.Check.Hierarchy.pairScopes (definition_table fixture)
  [] [] [childWriter] []
  [CyclithTests.Check.Hierarchy.parentNode;
   inst 1 (Some (InstId 0)) [] [] [] (itemsOf [childWriter] ++ [wireTo 2 1]) []]
  (design_roots fixture).
Example empty_flops_cannot_hide_inline_mixed_child :
  initialCycle mixedChild [] noExternal emptyTree emptyTree = Invalid.
Proof. vm_compute. reflexivity. Qed.
Example opaque_boundary_stops_design_traversal :
  initialCycle mixedChild [] opaqueChild emptyTree
    (install emptyTree (InstId 1) nestedOld) =
  Done (install emptyTree (InstId 1) nestedOld).
Proof. vm_compute. reflexivity. Qed.
End RouteAExamples.

Definition checkedNoExternal : CheckedEtrs := fun _ => None.
Example assembled_empty_flops_fit :
  FlopsFit fixture (checkedStates checkedNoExternal) (rootInstance fixture) emptyTree.
Proof.
  eapply assembleFlops_sound with (n := 1) (old := emptyTree).
  vm_compute. reflexivity.
Qed.
Example returned_cycle_has_combined_invariant :
  CycleStateFit fixture [] (checkedStates checkedNoExternal) dataInput dataInput /\
  TreeFitsEtrs fixture (checkedStates checkedNoExternal) (rootInstance fixture) dataInput.
Proof.
  eapply initialCycle_sound with (flops := emptyTree).
  vm_compute. reflexivity.
Qed.

Print Assumptions routeAEligibleb_sound.
Print Assumptions assembleFlops_sound.
Print Assumptions initialCycle_sound.
Print Assumptions RouteAExamples.empty_flops_cannot_hide_mixed_driver.

Definition resetPkg neg := Build_ModulePkg unit tt (SymId 4) neg.
Example reset_active_low :
  PositiveMap.find (symbolKey (SymId 4)) (variables (buildPreReset (resetPkg true))) =
    Some (bitValue 0).
Proof. vm_compute. reflexivity. Qed.
Example reset_active_high :
  PositiveMap.find (symbolKey (SymId 4)) (variables (buildPreReset (resetPkg false))) =
    Some (bitValue 1).
Proof. vm_compute. reflexivity. Qed.
Example reset_applies_sparse_update :
  buildReset (fun _ _ _ => (nestedPatch, emptyTree)) (resetPkg false) emptyTree nestedOld =
    trsT nestedOld nestedPatch.
Proof. reflexivity. Qed.
Example hard_error_over_missing :
  aggregate [@Missing nat; Exhausted] = Exhausted.
Proof. reflexivity. Qed.
Example comb_missing_is_deferred : hardErrors [@Missing nat; Done 3] = None.
Proof. reflexivity. Qed.
