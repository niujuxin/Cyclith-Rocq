From Stdlib Require Import List.
Require Import Cyclith.Activation.Exec.SzBits.
Require Import Cyclith.Activation.Proofs.BitLaws.
Require Import Cyclith.Activation.Spec.Bits.
Import ListNotations.
Local Open Scope Z_scope.

Example same_residue_different_width :
  let x := Build_SzBits 4 (bits.of_Z 4 3) in
  atWidth 8 x = None /\ szEqb x (Build_SzBits 8 (bits.of_Z 8 3)) = false.
Proof. vm_compute. split; reflexivity. Qed.

Example negative_digits :
  let bs := toLSB (bits.of_Z 4 (-3)) in
  bs = [true; false; true; true] /\ unsignedDigits bs = 13 /\ signedDigits bs = -3.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example one_bit_extensions :
  let x := bits.of_Z 1 1 in
  Zmod.unsigned (resizeBits 9 true x) = 511 /\
  Zmod.unsigned (resizeBits 9 false x) = 1.
Proof. vm_compute. split; reflexivity. Qed.

Example truncate_before_extension :
  let x := resizeBits 4 false (bits.of_Z 8 29) in
  Zmod.unsigned (resizeBits 8 true x) = 253.
Proof. vm_compute. reflexivity. Qed.

(* {3'b101, 5'b00110} = 8'ha6. The middle slice crosses the join. *)
Example unequal_width_join :
  let x := catBits (bits.of_Z 3 5) (bits.of_Z 5 6) in
  Zmod.unsigned x = 166 /\
  sliceBits 2 5 x = Some (bits.of_Z 5 9) /\
  sliceBits 7 1 x = Some (bits.of_Z 1 1) /\
  sliceBits 7 2 x = None /\ sliceBits (-1) 2 x = None.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* Old 1010, write 0111 under 0111, then clear under 0011. *)
Example overlapping_masks :
  let b := fun z => bits.of_Z 4 z in
  Zmod.unsigned (patch (patch (b 10) (b 7) (b 7)) (b 3) (b 0)) = 12.
Proof. vm_compute. reflexivity. Qed.
