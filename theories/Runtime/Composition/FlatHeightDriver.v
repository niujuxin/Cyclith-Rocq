From Stdlib Require Import List Lia.
From Cyclith Require Import Activation.Proofs.RegionLaws Activation.Proofs.Operands.
From Cyclith.Runtime Require Export Composition.FlatHeightActivation.
From Cyclith.Runtime Require Import Comb.ConcreteComb.
Import ListNotations.

Lemma flatHeight_independent {A X} (f g : X -> Result A) xs :
  (forall x, Refines (f x) (g x)) ->
  forall out, finishIndependent (map f xs) = Done out ->
    finishIndependent (map g xs) = Done out.
Proof.
  intros H out R. eapply finishIndependent_more; [|right; eauto|exact R].
  clear out R. induction xs; cbn; constructor; auto.
Qed.

Section Height.
Context (d : TypedDesign) (n m : nat) (L : n <= m).
Local Ltac chains := repeat first [apply refines_refl |
  apply runExpr_height; exact L | apply resolveTarget_height; exact L |
  apply activateFootprintChecked_height; exact L |
  apply refines_next; [|intro]].
Lemma captureOutput_height parent e binding v :
  Refines (captureOutput d parent n e binding v) (captureOutput d parent m e binding v).
Proof. destruct binding; cbn [captureOutput]; chains. Qed.
Lemma processEffect_height path p e :
  Refines (processEffect d path n p e) (processEffect d path m p e).
Proof. unfold processEffect. chains. Qed.
Lemma maskedExternalInput_height parent child env e supplied row :
  Refines (maskedExternalInput d parent child n env e supplied row)
    (maskedExternalInput d parent child m env e supplied row).
Proof. unfold maskedExternalInput. chains. destruct x0; chains. Qed.
Lemma maskedExternalOutput_height parent path env e supplied outputs row :
  Refines (maskedExternalOutput d parent n path env e supplied outputs row)
    (maskedExternalOutput d parent m path env e supplied outputs row).
Proof. unfold maskedExternalOutput. chains. apply captureOutput_height. Qed.
Lemma maskedExternalCall_more clocks etrs parent child path snapshot :
  CompletedRefines (maskedExternalCall d clocks etrs n parent child path snapshot)
    (maskedExternalCall d clocks etrs m parent child path snapshot).
Proof.
  unfold maskedExternalCall.
  apply completed_next; [apply completed_refl|intro box].
  destruct (externalInterface d clocks child box); [|apply completed_refl].
  do 4 (apply completed_next; [apply completed_refl|intro]).
  apply completed_next.
  - apply finishIndependent_more. induction (dataInputs d clocks child); cbn; constructor; auto.
    apply maskedExternalInput_height.
  - intro inputs. apply completed_next; [|intro; apply completed_refl].
    apply finishIndependent_more. induction (dataOutputs d child); cbn; constructor; auto.
    apply maskedExternalOutput_height.
Qed.
Lemma maskedExternalCall_height clocks etrs parent child path snapshot result :
  maskedExternalCall d clocks etrs n parent child path snapshot = Done result ->
  maskedExternalCall d clocks etrs m parent child path snapshot = Done result.
Proof. intro E. eapply maskedExternalCall_more; [right; eauto|exact E]. Qed.
Lemma runDriver_height clocks etrs driver snapshot :
  CompletedRefines (runDriver d clocks etrs n driver snapshot)
    (runDriver d clocks etrs m driver snapshot).
Proof.
  unfold runDriver. apply completed_next; [apply completed_refl|intro env].
  destruct (driver_body driver).
  - apply refines_completed. chains.
  - apply refines_completed. chains.
  - apply refines_completed. do 2 (apply refines_next; [apply refines_refl|intro]).
    apply refines_next; [destruct binding; chains|intro; chains].
  - apply refines_completed. do 3 (apply refines_next; [apply refines_refl|intro]).
    apply refines_next; [apply captureOutput_height|intro; apply refines_refl].
  - apply completed_next; [apply maskedExternalCall_more|intro; apply completed_refl].
Qed.
End Height.
