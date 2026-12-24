Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap Cyclith.Activation.Exec.Operands Cyclith.Activation.Exec.Address Cyclith.Activation.Exec.Deposit.
Require Import Cyclith.Activation.Spec.Operators Cyclith.Activation.Spec.Address Cyclith.Activation.Spec.Deposit.
Require Import CyclithTests.Check.Layout CyclithTests.Check.Target.
Require Import CyclithTests.Activation.Address.
Import ListNotations.

Definition observe e a v k := take e' <- store e a v; fetch (lookup e' k).
Example frozen_write : observe later bitAddress (val 1 0) (key 1) = Done (val 4 0) /\
  store emptyEnv bitAddress (val 1 1) = Missing /\
  observe emptyEnv wordAddress (val 4 13) (key 1) = Done (val 4 13) /\
  store later bitAddress (val 2 1) = Invalid.
Proof. vm_compute. repeat split. Qed.
Definition pair := Joined (Packed (info 4))
  (More (Within (Packed (info 1)) wordAddress (Lanes 0 1))
    (More (Within (Packed (info 3)) wordAddress (Lanes 1 3)) NoMore)).
Example different_widths : observe later pair (val 4 11) (key 1) = Done (val 4 7) /\
  (take a <- capture later aliasTarget; store later a (val 5 0)) = Unsafe /\
  store later (Within (Packed (info 2)) wordAddress (Lanes 3 2)) (val 2 3) = Invalid.
Proof. vm_compute. repeat split. Qed.
Definition words a b c d := VArray [val 4 a; val 4 b; val 4 c; val 4 d].
Definition matrix := Unpacked (Build_DeclRange 1 0) arrayLayout.
Definition row := Within arrayLayout (RootAt matrix (key 1)) (ElementAt 1).
Definition cells := bind emptyEnv (key 1) (VArray [words 1 2 3 4;words 5 6 7 8]).
Example row_write : observe cells row (words 10 11 12 13) (key 1) =
    Done (VArray [words 1 2 3 4;words 10 11 12 13]) /\
  store cells row (VArray [val 4 1]) = Invalid /\
  observe (bind emptyEnv (key 1) (words 1 2 3 4)) partAddress (VArray [val 4 9;val 4 6]) (key 1) =
    Done (words 1 2 9 6).
Proof. vm_compute. repeat split. Qed.
