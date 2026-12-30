From Stdlib Require Import List Bool Lia NArith.
From Cyclith.Runtime Require Export Comb.Capacity.
From Cyclith Require Import Activation.Proofs.Operands Check.Clock.
Import ListNotations.

(* Reachability is essential: a state guessing the values of undriven
   lanes can be stationary without being a result of Jacobi iteration. *)
Section Orbit.
Context (d : TypedDesign) (clocks : list SymbolId) (boxes : CombExternals) (h : nat).
Local Abbreviation step := (round d clocks boxes h).
Definition Complete start fixed :=
  Reachable step start fixed /\ step fixed = Done (fixed,false) /\
  partialOutputsBound d fixed = true.

Lemma checked_reachable cap a b :
  Reachable (capacityRound d clocks boxes h cap) a b -> Reachable step a b.
Proof.
  intros Path. induction Path as [|before after pending Path IH Run]; [constructor|].
  apply capacityRound_success in Run as [R _].
  eapply advance; eauto.
Qed.

Theorem capacity_design_complete n start fixed :
  runCapacityDesign d clocks boxes n h (Done start) = Done fixed ->
  Complete start fixed.
Proof.
  unfold runCapacityDesign, settleCapacityFrom.
  destruct (uniqueInputTargets d && uniqueActivePortInternals d); [|discriminate].
  cbn [next]. destruct (N.leb _ _); [|discriminate].
  intro R. apply settleLoop_sound in R as [A [B C]].
  - apply capacityRound_success in B as [B _]. split; [eapply checked_reachable; eauto|auto].
  - intros; now apply partialIdentical_spec.
Qed.

Theorem complete_all_drivers start fixed : Complete start fixed ->
  forall driver, In driver (enumerateDrivers d clocks (selectedExternal boxes)) ->
  exists patch, runDriver d clocks boxes h driver fixed = Done patch.
Proof.
  intros [_ [F _]] driver D. unfold round, finishRound in F.
  remember (map (fun driver => runDriver d clocks boxes h driver fixed)
    (enumerateDrivers d clocks (selectedExternal boxes))) as rs eqn:E in F.
  destruct (Nat.max (hardErrors rs) (hardRank (mergeEffects d fixed (effects rs)))) as [|[|[|k]]] eqn:K; try discriminate.
  destruct (mergeEffects d fixed (effects rs)); cbn [next] in F; try discriminate.
  injection F as _ P. assert (Z : hardErrors rs = 0) by lia.
  pose proof (no_hard_no_pending rs Z P) as A.
  rewrite E in A. rewrite Forall_map, Forall_forall in A. exact (A driver D).
Qed.

Theorem capacity_design_unique n m start a b :
  runCapacityDesign d clocks boxes n h (Done start) = Done a ->
  runCapacityDesign d clocks boxes m h (Done start) = Done b -> a = b.
Proof.
  intros A B. apply capacity_design_complete in A as [R [F _]].
  apply capacity_design_complete in B as [S [G _]].
  eapply concreteFixed_unique; eauto.
Qed.

(* Compare against any extension closed under the consequences of a
   successful round, even when that extension is not itself reachable. *)
Definition ClosedUnderPublication candidate :=
  forall a b pending, SnapshotRefines a candidate ->
    step a = Done (b,pending) -> SnapshotRefines b candidate.
Theorem capacity_design_least n start fixed candidate :
  runCapacityDesign d clocks boxes n h (Done start) = Done fixed ->
  SnapshotRefines start candidate -> ClosedUnderPublication candidate ->
  SnapshotRefines fixed candidate.
Proof.
  intros R I C. apply capacity_design_complete in R as [A _].
  clear n. induction A; [exact I|]. eapply C; eauto.
Qed.
End Orbit.
