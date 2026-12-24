Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Spec.Operators Cyclith.Activation.Spec.Eval Cyclith.Activation.Spec.Address.
Local Open Scope Z_scope.

(* IEEE §11.4.1. rhsView is a read-only observation in the original
   environment, not a prescription to execute the target twice. Its
   compound branch retains the inner and outer conversions separately. *)
Definition Assigns d owner body env a addr v :=
  Resolves d owner body env (assignment_target a) addr /\
  Eval d owner body env (rhsView a) v.

(* §11.4.2. Only the stored result is observable in statement position.
   UpdateOK requires an integral target and an identity conversion. *)
Definition StepsByOne op x y := szWidth y = szWidth x /\
  raw y = (match op with Increment => raw x + 1 | Decrement => raw x - 1 end)
    mod 2 ^ Z.pos (szWidth x).
Definition Updates d owner body env target op addr v :=
  Resolves d owner body env target addr /\ exists x y,
    Eval d owner body env (targetView target) (VBits x) /\ StepsByOne op x y /\ v = VBits y.

Definition Captures d owner body env stmt addr v := match stmt with
  | SAssign a => Assigns d owner body env a addr v
  | SIncDec _ target op _ _ => Updates d owner body env target op addr v
  | _ => False end.
