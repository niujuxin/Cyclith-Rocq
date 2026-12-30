Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Masked.Statement.
Require Import Cyclith.Activation.Masked.Output.
Require Import CyclithTests.IR.Structure.
Require Import CyclithTests.Check.Layout CyclithTests.Check.Expr CyclithTests.Check.Target CyclithTests.Check.Assignment.
Require Import CyclithTests.Activation.Address.
Import ListNotations.

(* A change of signedness before widening must not be fused away. *)
Definition unsignedFirst := OutputConvert (castStep 1 2)
  (OutputConvert (castStep 3 1) (ChildResult (TyId 3))).
Example intermediate_sign : outputb arithmetic (TyId 3) unsignedFirst = true /\
  runOutput arithmetic (val 4 13) unsignedFirst = Done (val 5 13) /\
  runOutput arithmetic (val 4 13) (OutputConvert (castStep 3 2) (ChildResult (TyId 3))) =
    Done (val 5 29) /\ runOutput arithmetic (val 3 5) unsignedFirst = Invalid.
Proof. vm_compute. repeat split. Qed.

Definition arrays := fixture [entry 2 (TyUnpackedArray ascending (TyId 1));vector;scalar] [].
Definition data := VArray [val 4 3;val 4 2;val 4 1;val 4 0].
Example array_hole : runOutput arrays data (ChildResult (TyId 2)) = Done data /\
  runOutput arrays (val 16 12816) (ChildResult (TyId 2)) = Invalid /\
  runOutput arrays data (OutputConvert (castStep 2 1) (ChildResult (TyId 2))) = Invalid.
Proof. vm_compute. repeat split. Qed.

Definition route e b v := capturePartialOutput targets pass_owner
  (statementBody (runStmtPartial targets pass_owner 0)) (fullEnv e) b v.
Definition indexed := OutputValue (atIndex inputBit) (ChildResult (TyId 0)).
Example parent_index : route (indexEnv 0) indexed (val 1 1) = Done (Some (bitAddress,val 1 1)) /\
  route emptyEnv indexed (val 1 1) = Missing /\
  route later (InputValue inputBit) (val 1 1) = Invalid /\
  route later (OpenOutput ExplicitOpen) (val 1 1) = Done None /\
  (take w <- route later (OpenOutput OmittedAssociation) (val 1 0);
   take e <- storePartialOutput targets (fullEnv later) w;
   Done (partialData e)) = Done later.
Proof. vm_compute. repeat split. Qed.
