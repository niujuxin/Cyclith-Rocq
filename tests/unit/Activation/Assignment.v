Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap Cyclith.Activation.Exec.Operands Cyclith.Activation.Exec.Eval Cyclith.Activation.Exec.Address Cyclith.Activation.Exec.Deposit Cyclith.Activation.Exec.Assignment.
Require Import CyclithTests.IR.Structure.
Require Import CyclithTests.Check.Layout CyclithTests.Check.Expr CyclithTests.Check.Target CyclithTests.Check.Assignment.
Require Import CyclithTests.Activation.Address.

Definition issueOne := captureWrite targets pass_owner (returnBody targets pass_owner 0).
Definition wordTarget := dest 1 1.
Definition compound op := SAssign (stmt Blocking wordTarget (update op 1)).
Definition change op form := SIncDec (ann 21) wordTarget op form (castStep 1 1).
Definition wordEnv i n := bind (indexEnv i) (key 1) (val 4 n).
Example direct_without_old :
  issueOne (indexEnv 1) (SAssign (stmt Blocking wordTarget (DirectRhs (widen 1)))) =
    Done (wordAddress,val 4 1) /\
  issueOne (indexEnv 1) (compound BAdd) = Missing /\
  issueOne (wordEnv 0 6) (compound BDiv) = Unsafe /\
  issueOne (wordEnv 1 15) (compound BAdd) = Done (wordAddress,val 4 0).
Proof. vm_compute. repeat split. Qed.
Example wrapping_updates :
  issueOne (wordEnv 0 15) (change Increment PrefixWritten) = Done (wordAddress,val 4 0) /\
  issueOne (wordEnv 0 15) (change Increment PostfixWritten) = Done (wordAddress,val 4 0) /\
  issueOne (wordEnv 0 0) (change Decrement PrefixWritten) = Done (wordAddress,val 4 15) /\
  issueOne (wordEnv 0 0) (change Decrement PostfixWritten) = Done (wordAddress,val 4 15).
Proof. vm_compute. repeat split. Qed.
Definition delayed := SAssign (stmt Nonblocking (atIndex inputBit) (DirectRhs inputBit)).
Example frozen_pair : WFStmt targets here pass_scope delayed /\
  issueOne (indexEnv 0) delayed = Done (bitAddress,val 1 0) /\
  (take w <- issueOne (indexEnv 0) delayed;
   take e <- store later (fst w) (snd w); fetch (lookup e (key 1))) = Done (val 4 0).
Proof. split; [apply checkAssignment_sound; reflexivity|vm_compute; split; reflexivity]. Qed.
