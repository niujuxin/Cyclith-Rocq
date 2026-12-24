Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap Cyclith.Activation.Exec.Operands Cyclith.Activation.Exec.Operators Cyclith.Activation.Exec.Eval.
Require Import Cyclith.Activation.Spec.Operands Cyclith.Activation.Spec.Operators Cyclith.Activation.Spec.Eval Cyclith.Activation.Spec.Claims.
Require Import CyclithTests.IR.Structure.
Require Import CyclithTests.Check.Layout CyclithTests.Check.Expr.
Require Import Cyclith.Activation.Proofs.StorageLaws.
Import ListNotations.
Local Open Scope Z_scope.

Definition val w z := VBits (number w z).
Definition ann n := ea 0 (TyId n).
Definition lit n bs := EConstant (ann n) (Build_TypedConstant (TyId n) (StaticBits bs)).
Definition zero := lit 1 [Bit0;Bit0;Bit0;Bit0].
Definition neg := lit 3 [Bit1;Bit0;Bit0;Bit1].
Definition bad := bin 1 BDiv zero zero.
Definition probe := evaluate arithmetic (InstId 0) 0 emptyEnv.
Example demanded_paths :
  probe (bin 0 BLogicalAnd zero bad) = Done (val 1 0) /\
  probe (bin 0 BLogicalOr neg bad) = Done (val 1 1) /\
  probe (EConditional (ann 1) zero bad zero) = Done (val 4 0) /\
  probe (bin 1 BAnd zero bad) = Unsafe /\ probe (bin 1 BMod zero zero) = Unsafe.
Proof. vm_compute. repeat split. Qed.
Example wrong_or_missing :
  probe inputBit = Missing /\ probe (lit 1 [Bit1]) = Invalid /\
  probe (lit 0 [BitX]) = Unsafe /\ probe (lit 0 [BitZ]) = Unsafe /\
  evaluate arithmetic (InstId 0) 0 (bind emptyEnv (InstanceSlot (SymId 0)) (val 4 1)) inputBit = Invalid.
Proof. vm_compute. repeat split. Qed.
Definition wideCount := lit 2 [Bit0;Bit0;Bit0;Bit0;Bit1].
Example shifts : probe (bin 3 BAshr neg wideCount) = Done (val 4 15) /\
  probe (bin 3 BShr neg wideCount) = Done (val 4 0) /\
  probe (bin 3 BAshl neg wideCount) = Done (val 4 0).
Proof. vm_compute. repeat split. Qed.
Example signed_overflow : probe (bin 3 BDiv (lit 3 [Bit0;Bit0;Bit0;Bit1])
  (lit 3 [Bit1;Bit1;Bit1;Bit1])) = Done (val 4 8).
Proof. vm_compute. reflexivity. Qed.
Definition rag := Unpacked (Build_DeclRange 1 0) (Unpacked ascending (Packed (info 1))).
Definition row := StaticElements (map (fun b => StaticBits [b]) [Bit0;Bit1;Bit1;Bit0]).
Example nested : materialize rag (StaticElements [row;row]) =
  Done (VArray (repeat (VArray [val 1 0; val 1 1; val 1 1; val 1 0]) 2)) /\
  materialize rag (StaticElements [row; StaticElements []]) = Invalid.
Proof. vm_compute. repeat split. Qed.
Example windows :
  selectValue arithmetic (TyId 1) (val 4 10) (upward (-2) 2) = Done (val 2 2) /\
  selectValue arithmetic (TyId 1) (val 4 10) (downward (-1) 2) = Done (val 2 2) /\
  selectValue arithmetic (TyId 1) (val 4 10) (upward 1 2) = Unsafe /\
  selectValue arithmetic (TyId 1) (val 4 10) (Fixed (Build_DeclRange 0 (-1))) = Unsafe.
Proof. vm_compute. repeat split. Qed.
Example function_exit : forall f v,
  finishCall f (FellThrough emptyEnv) = Missing /\
  finishCall f (FellThrough (bind emptyEnv (LocalSlot (result_symbol f)) v)) = Done v /\
  finishCall f (Returned v) = Done v.
Proof.
  intros. unfold finishCall. rewrite lookup_empty, lookup_bind. repeat split.
Qed.
