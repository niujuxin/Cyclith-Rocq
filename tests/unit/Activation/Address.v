Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap Cyclith.Activation.Exec.Operands Cyclith.Activation.Exec.Eval Cyclith.Activation.Exec.Address.
Require Import Cyclith.Activation.Spec.Operators Cyclith.Activation.Spec.Address.
Require Import CyclithTests.IR.Structure.
Require Import CyclithTests.Check.Layout CyclithTests.Check.Expr CyclithTests.Check.Target.
Import ListNotations.

Definition val w z := VBits (number w z).
Definition key i := InstanceSlot (SymId i).
Definition capture := resolveTarget targets pass_owner (returnBody targets pass_owner 0).
Definition indexEnv z := bind emptyEnv (key 0) (val 1 z).
Definition wordAddress := RootAt (Packed (info 4)) (key 1).
Definition bitAddress := Within (Packed (info 1)) wordAddress (Lanes 1%Z 1).
(* [-2:1] at index 0 addresses lane one. No old word is needed. *)
Example capture_before_binding : capture (indexEnv 0) (atIndex inputBit) = Done bitAddress /\
  readAddress (indexEnv 0) bitAddress = Missing /\
  capture emptyEnv (atIndex inputBit) = Missing /\ capture emptyEnv (dest 0 0) = Invalid.
Proof. vm_compute. repeat split. Qed.
Definition later := bind (indexEnv 1) (key 1) (val 4 2).
Example frozen_index : readAddress later bitAddress = Done (val 1 1) /\
  evaluate targets pass_owner 0 later (targetView (atIndex inputBit)) = Done (val 1 0).
Proof. vm_compute. repeat split. Qed.
Definition plan env x := take a <- capture env x; packedPlan a.
Definition seg k path lo n := Build_Segment (Build_LeafAddr k path) lo n.
Example field_order : plan emptyEnv (joined (dest 3 0)) =
  Done [seg (key 2) [] 0%Z 4;seg (key 3) [] 0%Z 1].
Proof. vm_compute. reflexivity. Qed.
Definition aliasTarget := LConcat (ea 3 (TyId 5))
  (LCons (dest 1 1) (LCons (atIndex inputBit) LNil)).
Example typed_overlap : inferTarget targets here aliasTarget = Some (Packed (info 5)) /\
  plan (indexEnv 0) aliasTarget = Unsafe.
Proof. vm_compute. split; reflexivity. Qed.
Example boundaries : separateb [seg (key 1) [0%nat] 0%Z 3;seg (key 1) [0%nat] 3%Z 1;
  seg (key 1) [1%nat] 0%Z 4;seg (LocalSlot (SymId 1)) [0%nat] 0%Z 4] = true /\
  separateb [seg (key 1) [] 2%Z 2;seg (key 2) [] 0%Z 4;seg (key 1) [] 1%Z 2] = false.
Proof. vm_compute. split; reflexivity. Qed.
Definition arrayLayout := Unpacked ascending (Packed (info 4)).
Definition partAddress := Within (Unpacked (Build_DeclRange 0%Z 1%Z) (Packed (info 4)))
  (RootAt arrayLayout (key 1)) (ArrayPart 2 2).
Example rebase_slice : packedPlan (Within (Packed (info 4)) partAddress (ElementAt 1)) =
  Done [seg (key 1) [3%nat] 0%Z 4] /\ traceSegment partAddress [2%nat] 0%Z 4 = None /\
  locate targets (TyId 1) (Packed (info 4)) (upward 1 2) = Unsafe /\
  locate targets (TyId 1) (Packed (info 4)) (downward (-2) 2) = Unsafe.
Proof. vm_compute. repeat split. Qed.
