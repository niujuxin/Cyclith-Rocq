Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Core.Case.
Require Import CyclithTests.IR.Structure.
Require Import CyclithTests.Check.Expr.
Import ListNotations.
Local Open Scope N_scope.

Definition arm l tail := CACons (ann 1) (@Build_NonEmpty CaseLabel l []) (SNull (ann 2)) tail.
Definition fallback := CADefault (ann 3) (SNull (ann 4)).
Definition exactArms l := arm (ValueLabel inputBit) (fallback (arm l CANil)).
Example middle_default : WFCaseHead arithmetic ExactCase inputBit (exactArms (ValueLabel inputBit)).
Proof. apply checkCaseHead_sound. reflexivity. Qed.
Example late_width : checkCaseHead arithmetic ExactCase inputBit (exactArms (ValueLabel (widen 1))) = false.
Proof. reflexivity. Qed.
Example duplicate_default : checkCaseHead arithmetic ExactCase inputBit
  (fallback (exactArms (ValueLabel inputBit))) = false.
Proof. reflexivity. Qed.
Example empty_case : checkCaseHead arithmetic ExactCase inputBit CANil = false.
Proof. reflexivity. Qed.
Definition mask b cs vs := MaskLabel (Build_CaseMask 4 cs vs [Bit1;b;Bit0;Bit1]).
Definition care := [true;false;true;true].
Definition values := [true;false;false;true].
Definition masked l := checkCaseHead arithmetic StaticCaseZ (widen 1) (arm l CANil).
Example wildcard : WFCaseHead arithmetic StaticCaseZ (widen 1) (arm (mask BitZ care values) CANil).
Proof. apply checkCaseHead_sound. reflexivity. Qed.
Example wrong_mode : masked (ValueLabel (widen 1)) = false.
Proof. reflexivity. Qed.
Example x_as_z : masked (mask BitX care values) = false.
Proof. reflexivity. Qed.
Example shifted_mask : masked (mask BitZ [true;true;false;true] values) = false.
Proof. reflexivity. Qed.
Example short_values : masked (mask BitZ care [true;false;false]) = false.
Proof. reflexivity. Qed.
Example stale_bit : masked (mask BitZ care [true;false;true;true]) = false.
Proof. reflexivity. Qed.
