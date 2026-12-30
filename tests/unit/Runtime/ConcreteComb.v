From Stdlib Require Import List.
Require Import Cyclith.Runtime.Comb.Publication.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Activation.Exec.SzBits.
Require Import Cyclith.Activation.Exec.Value.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Exec.Operands.
Require Import Cyclith.Activation.Spec.Address.
Require Import Cyclith.Check.Core.Layout.
Import ListNotations.
Local Open Scope string_scope.
Definition pi := Build_PackedInfo 8 Unsigned DeclaredTwoState.
Definition bitPi := Build_PackedInfo 1 Unsigned DeclaredTwoState.
Definition l := Packed pi.
Definition origin := NoSourceOrigin RootEnvironmentOrigin.
Definition bitType := Build_TypeEntry (TyIntegral (Build_AtomicIntegralInfo AtomBit bitPi)) origin.
Definition byteType := Build_TypeEntry (TyPackedArray (Build_DeclRange 7 0) (TyId 1) pi) origin.
Definition sym0 := Build_Symbol "b" (TyId 0) (ScId 0) (InstanceOwner (InstId 0))
  (DefId 0) MutableVariable NoNet StaticLifetime None origin.
Definition d := Build_TypedDesign [(TyId 0,byteType);(TyId 1,bitType)] [] [(SymId 0,sym0)] [] [] [] [] [] [] []
  (Build_NonEmpty _ (InstId 0) []).
Definition byte n := VBits (Build_SzBits 8 (bits.of_Z 8 n)).
Definition w := scoped [] (RootAt l (InstanceSlot (SymId 0))) (byte 7).
Definition snap0 := mkPartialHMap emptyTree emptyTree.
Example whole_write_allocates :
  match mergeEffects d snap0 [[w]] with
  | Done snap => lookup (enter (treeData snap)) (InstanceSlot (SymId 0)) = Some (byte 7)
  | _ => False end.
Proof. vm_compute. reflexivity. Qed.
Example overlapping_drivers_rejected : mergeEffects d snap0 [[w];[w]] = Invalid.
Proof. vm_compute. reflexivity. Qed.
Example different_instances_are_disjoint :
  writesApart w (scoped [InstId 2] (write_address w) (byte 9)) = true.
Proof. reflexivity. Qed.
Definition half := Packed (Build_PackedInfo 4 Unsigned DeclaredTwoState).
Definition nibble lo n := scoped []
  (Within half (RootAt l (InstanceSlot (SymId 0))) (Lanes lo 4))
  (VBits (Build_SzBits 4 (bits.of_Z 4 n))).
Definition start := mkPartialHMap (save emptyTree (bind emptyEnv (InstanceSlot (SymId 0)) (byte 0))) emptyTree.
Example disjoint_slices_merge :
  match mergeEffects d snap0 [[nibble 0 3]; [nibble 4 10]] with
  | Done snap => lookup (enter (treeData snap)) (InstanceSlot (SymId 0)) = Some (byte 163)
  | _ => False end.
Proof. vm_compute. reflexivity. Qed.
Example partial_write_allocates :
  match mergeEffects d snap0 [[nibble 0 3]] with
  | Done snap =>
      match partialNode [] snap with
      | Done e => maskAt e (InstanceSlot (SymId 0)) = 15%N /\
          readAddress e (write_address (nibble 0 3)) = Done (VBits (Build_SzBits 4 (bits.of_Z 4 3))) /\
          readAddress e (RootAt l (InstanceSlot (SymId 0))) = Missing
      | _ => False end
  | _ => False end.
Proof. vm_compute. repeat split; reflexivity. Qed.
Example failure_publishes_no_effect :
  successfulEffects [Done [w]; Missing; Unsafe; Exhausted; Invalid] = [[w]] /\
  deferredEffects [Done [w]; Missing; Invalid] = true.
Proof. split; reflexivity. Qed.
Definition finishConcreteRound snap (rs : list (Result CombEffect)) :=
  match Nat.max (hardErrors rs) (hardRank (mergeEffects d snap (effects rs))) with
  | O => take after <- mergeEffects d snap (effects rs); Done (after, pending rs)
  | rank => raiseHard rank
  end.
Example conflicting_successes_dominate_unsafe :
  finishConcreteRound snap0 [Done [w];Unsafe;Done [w]] = Invalid.
Proof. vm_compute. reflexivity. Qed.
Example conflicting_successes_dominate_exhausted :
  finishConcreteRound snap0 [Exhausted;Done [w];Done [w]] = Invalid.
Proof. vm_compute. reflexivity. Qed.
Example conflicting_successes_error_permutation :
  finishConcreteRound snap0 [Done [w];Unsafe;Done [w];Exhausted] =
  finishConcreteRound snap0 [Exhausted;Done [w];Done [w];Unsafe].
Proof. vm_compute. reflexivity. Qed.

Definition malformed := scoped [InstId 2]
  (RootAt l (InstanceSlot (SymId 0)))
  (VBits (Build_SzBits 4 (bits.of_Z 4 0))).
Definition withChild := mkPartialHMap (install emptyTree (InstId 2) emptyTree) emptyTree.
Example merge_missing_cannot_hide_invalid :
  mergeEffects d withChild [[nibble 0 3];[malformed]] = Invalid.
Proof. vm_compute. reflexivity. Qed.
Example merge_invalid_before_missing :
  mergeEffects d withChild [[malformed];[nibble 0 3]] = Invalid.
Proof. vm_compute. reflexivity. Qed.
(* Disjoint sparse writes merge cleanly in either driver order. *)
Example disjoint_sparse_initialization_order_independent :
  disjointEffects [[nibble 0 3]; [nibble 4 10]] = true /\
  mergeEffects d snap0 [[nibble 0 3]; [nibble 4 10]] =
  mergeEffects d snap0 [[nibble 4 10]; [nibble 0 3]].
Proof. vm_compute. split; reflexivity. Qed.
Example merge_invalid_dominates_driver_unsafe :
  finishConcreteRound withChild
    [Done [nibble 0 3]; Unsafe; Done [malformed]] = Invalid.
Proof. vm_compute. reflexivity. Qed.
Example valid_merge_preserves_unsafe_priority :
  finishConcreteRound snap0 [Exhausted;Done [w];Missing;Unsafe] = Unsafe.
Proof. vm_compute. reflexivity. Qed.
Example valid_merge_preserves_exhausted_priority :
  finishConcreteRound snap0 [Done [nibble 0 3];Exhausted] = Exhausted.
Proof. vm_compute. reflexivity. Qed.
