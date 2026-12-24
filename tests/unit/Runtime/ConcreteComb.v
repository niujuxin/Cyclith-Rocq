From Stdlib Require Import List.
Require Import Cyclith.Runtime.Comb.ConcreteComb.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Activation.Exec.SzBits.
Require Import Cyclith.Activation.Exec.Value.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Exec.Operands.
Require Import Cyclith.Activation.Spec.Address.
Require Import Cyclith.Check.Core.Layout.
Import ListNotations.
Definition l := Packed (Build_PackedInfo 8 Unsigned DeclaredTwoState).
Definition byte n := VBits (Build_SzBits 8 (bits.of_Z 8 n)).
Definition w := scoped [] (RootAt l (InstanceSlot (SymId 0))) (byte 7).
Example whole_write_allocates :
  match mergeEffects emptyTree [[w]] with
  | Done tree => lookup (enter tree) (InstanceSlot (SymId 0)) = Some (byte 7)
  | _ => False end.
Proof. vm_compute. reflexivity. Qed.
Example overlapping_drivers_rejected : mergeEffects emptyTree [[w];[w]] = Invalid.
Proof. vm_compute. reflexivity. Qed.
Example different_instances_are_disjoint :
  writesApart w (scoped [InstId 2] (write_address w) (byte 9)) = true.
Proof. reflexivity. Qed.
Definition half := Packed (Build_PackedInfo 4 Unsigned DeclaredTwoState).
Definition nibble lo n := scoped []
  (Within half (RootAt l (InstanceSlot (SymId 0))) (Lanes lo 4))
  (VBits (Build_SzBits 4 (bits.of_Z 4 n))).
Definition start := save emptyTree (bind emptyEnv (InstanceSlot (SymId 0)) (byte 0)).
Example disjoint_slices_merge :
  match mergeEffects start [[nibble 0 3]; [nibble 4 10]] with
  | Done tree => lookup (enter tree) (InstanceSlot (SymId 0)) = Some (byte 163)
  | _ => False end.
Proof. vm_compute. reflexivity. Qed.
Example partial_write_missing : mergeEffects emptyTree [[nibble 0 3]] = Missing.
Proof. vm_compute. reflexivity. Qed.
Example failure_publishes_no_effect :
  successfulEffects [Done [w]; Missing; Unsafe; Exhausted; Invalid] = [[w]] /\
  deferredEffects [Done [w]; Missing; Invalid] = true.
Proof. split; reflexivity. Qed.
Example conflicting_successes_dominate_unsafe :
  finishConcreteRound emptyTree [Done [w];Unsafe;Done [w]] = Invalid.
Proof. vm_compute. reflexivity. Qed.
Example conflicting_successes_dominate_exhausted :
  finishConcreteRound emptyTree [Exhausted;Done [w];Done [w]] = Invalid.
Proof. vm_compute. reflexivity. Qed.
Example conflicting_successes_error_permutation :
  finishConcreteRound emptyTree [Done [w];Unsafe;Done [w];Exhausted] =
  finishConcreteRound emptyTree [Exhausted;Done [w];Done [w];Unsafe].
Proof. vm_compute. reflexivity. Qed.

Definition malformed := scoped [InstId 2]
  (RootAt l (InstanceSlot (SymId 0)))
  (VBits (Build_SzBits 4 (bits.of_Z 4 0))).
Definition withChild := install emptyTree (InstId 2) emptyTree.
Example merge_missing_cannot_hide_invalid :
  mergeEffects withChild [[nibble 0 3];[malformed]] = Invalid.
Proof. vm_compute. reflexivity. Qed.
Example merge_invalid_before_missing :
  mergeEffects withChild [[malformed];[nibble 0 3]] = Invalid.
Proof. vm_compute. reflexivity. Qed.
(* Both effects pass the disjointness check: the first sparse write initializes
   its own slice, while the second sparse write needs the other slice from the
   common snapshot. The merged result is Missing in either driver order. *)
Example disjoint_sparse_initialization_order_independent :
  disjointEffects [[nibble 0 3]; [nibble 4 10]] = true /\
  mergeEffects emptyTree [[nibble 0 3]; [nibble 4 10]] = Missing /\
  mergeEffects emptyTree [[nibble 4 10]; [nibble 0 3]] = Missing.
Proof. vm_compute. repeat split; reflexivity. Qed.
Example merge_invalid_dominates_driver_unsafe :
  finishConcreteRound withChild
    [Done [nibble 0 3]; Unsafe; Done [malformed]] = Invalid.
Proof. vm_compute. reflexivity. Qed.
Example valid_merge_preserves_unsafe_priority :
  finishConcreteRound emptyTree [Exhausted;Done [w];Missing;Unsafe] = Unsafe.
Proof. vm_compute. reflexivity. Qed.
Example missing_merge_does_not_hide_driver_exhaustion :
  finishConcreteRound emptyTree [Done [nibble 0 3];Exhausted] = Exhausted.
Proof. vm_compute. reflexivity. Qed.
