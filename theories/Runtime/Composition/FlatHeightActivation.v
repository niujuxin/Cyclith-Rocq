From Stdlib Require Import Lia.
From Cyclith Require Export Activation.Masked.HeightLaws.
From Cyclith Require Import Activation.Proofs.RegionLaws Activation.Proofs.Operands.
From Cyclith.Runtime Require Import Trace.Footprints.

Theorem activateFootprintChecked_height d n m p e : n <= m ->
  Refines (activateFootprintChecked d n p e) (activateFootprintChecked d m p e).
Proof.
  intro L. unfold activateFootprintChecked. apply refines_next;
    [now apply activate_height|intro; apply refines_refl].
Qed.
