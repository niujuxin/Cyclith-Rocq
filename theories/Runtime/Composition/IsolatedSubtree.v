From Stdlib Require Import List.
From Cyclith.Runtime Require Export Composition.IsolatedSubtreeBase
  Cycle.MaskedMTrs Edge.Preservation Core.PatchFits.
From Cyclith.Runtime Require Import Comb.FixedPoint.
From Cyclith Require Import Activation.Proofs.Operands.

Definition flatSettleAt (d : TypedDesign) (clocks : list SymbolId)
    (j : InstanceId) (n h : nat) (i s : HMap) : Result PartialHMap :=
  maskedSettle (projectRoot d j) clocks (fun _ => None) n h i s.

Definition FlatAt d clocks j i s t : Prop :=
  exists n h, flatSettleAt d clocks j n h i s = Done t.

Theorem FlatAt_unique d clocks j n m h i s t t' :
  flatSettleAt d clocks j n h i s = Done t ->
  flatSettleAt d clocks j m h i s = Done t' -> t = t'.
Proof.
  unfold flatSettleAt, maskedSettle.
  destruct (initialMaskedCycle (projectRoot d j) clocks
    (cycleChecks (fun _ => None)) i s) as [start| | | |] eqn:Start.
  - apply capacity_design_unique.
  - unfold runCapacityDesign. destruct (_ && _); discriminate.
  - unfold runCapacityDesign. destruct (_ && _); discriminate.
  - unfold runCapacityDesign. destruct (_ && _); discriminate.
  - unfold runCapacityDesign. destruct (_ && _); discriminate.
Qed.

Definition isolatedRun (d : TypedDesign) (clocks : list SymbolId)
    (j : InstanceId) (n h : nat) (i s u o : HMap) : Prop :=
  exists t ports,
    flatSettleAt d clocks j n h i s = Done t /\
    describePorts d (dataOutputs d j) = Done ports /\
    edgeTree d (fun _ => None) (length (instance_table d)) h j t = Done u /\
    extractPartialOutputs ports t = Done o.

Definition IsolatedCycle d clocks j i s u o : Prop :=
  exists n h, isolatedRun d clocks j n h i s u o.

Theorem isolatedRun_sound d clocks j n h i s u o :
  isolatedRun d clocks j n h i s u o -> IsolatedCycle d clocks j i s u o.
Proof. intros R. now exists n,h. Qed.

Theorem isolatedRun_flatSettleAt d clocks j n h i s t ports u o :
  flatSettleAt d clocks j n h i s = Done t ->
  describePorts d (dataOutputs d j) = Done ports ->
  edgeTree d (fun _ => None) (length (instance_table d)) h j t = Done u ->
  extractPartialOutputs ports t = Done o ->
  IsolatedCycle d clocks j i s u o.
Proof. intros S P E O. exists n,h,t,ports. auto. Qed.

Theorem isolatedRun_deterministic d clocks j n h i s u o v y :
  isolatedRun d clocks j n h i s u o ->
  isolatedRun d clocks j n h i s v y -> u = v /\ o = y.
Proof.
  intros [t [ports [S [P [E O]]]]] [t' [ports' [S' [P' [E' O']]]]].
  assert (t'=t) by congruence. subst t'.
  assert (ports'=ports) by congruence. subst ports'. split; congruence.
Qed.

Theorem isolatedRun_rounds_deterministic d clocks j n m h i s u o v y :
  isolatedRun d clocks j n h i s u o ->
  isolatedRun d clocks j m h i s v y -> u = v /\ o = y.
Proof.
  intros [t [ports [S [P [E O]]]]] [t' [ports' [S' [P' [E' O']]]]].
  assert (t=t') by (eapply FlatAt_unique; eassumption). subst t'.
  assert (ports'=ports) by congruence. subst ports'. split; congruence.
Qed.

Theorem isolatedRun_update_fits d clocks j n h i s u o :
  isolatedRun d clocks j n h i s u o -> PatchFits.UpdateFits d emptyEtrs j u.
Proof.
  intros [t [ports [_ [_ [E _]]]]].
  eapply (edgeTree_updateFits d (fun _ => None) emptyEtrs).
  - intros. reflexivity.
  - intros. discriminate.
  - exact E.
Qed.

Theorem IsolatedCycle_updateFits d clocks j i s u o :
  IsolatedCycle d clocks j i s u o -> PatchFits.UpdateFits d emptyEtrs j u.
Proof. intros [n [h R]]. now apply (isolatedRun_update_fits d clocks j n h i s u o). Qed.

Theorem isolatedRun_trsT_preserves d clocks j n h i s u o :
  PatchFits.FlopsFit d emptyEtrs j s -> isolatedRun d clocks j n h i s u o ->
  PatchFits.FlopsFit d emptyEtrs j (trsT s u).
Proof.
  intros F R. apply PatchFits.trsT_flops_fit; [exact F|].
  exact (isolatedRun_update_fits d clocks j n h i s u o R).
Qed.
