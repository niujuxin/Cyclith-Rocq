From Stdlib Require Import List Bool FMapPositive.
Require Export Cyclith.Runtime.Core.FastInitial.
Require Export Cyclith.Runtime.Native.NativeMTrs.
Require Import Cyclith.Runtime.Comb.ConcreteComb.
Import ListNotations.

Definition indexedFlopsComplete ix :=
  fix go fuel j (s : HMap) : bool :=
  match fuel, ixInstance ix j with
  | S n, Some e =>
      forallb (fun row => if indexedFlopsKeyb ix j (fst row) then
        match lookup (enter s) (InstanceSlot (fst row)) with Some _ => true | _ => false end
        else true) (symbol_table (idx_source ix)) &&
      forallb (fun k => match child s k with
        | None => false | Some t => go n k t end) (selected_children e)
  | _, _ => false end.

Lemma indexedFlopsComplete_eq d n j s :
  indexedFlopsComplete (indexDesign d) n j s = flopsComplete d n j s.
Proof.
  revert j s. induction n as [|n IH]; intros j s;
    cbn [indexedFlopsComplete flopsComplete flopsCompleteWith]; [reflexivity|].
  rewrite ixInstance_eq. fold (entry d j).
  destruct (entry d j) as [e|]; [|reflexivity].
  assert (K : indexedFlopsKeyb (indexDesign d) j = flopsKeyb d j).
  { unfold indexedFlopsKeyb, flopsKeyb, flopsKeybWith. rewrite idx_edge_eq. reflexivity. }
  rewrite K. unfold flopsKeyb, flopsKeybWith. f_equal.
  apply initial_forallb_ext. intro k. destruct (child s k); [apply IH|reflexivity].
Qed.

Definition indexedCheckNativeState ix s :=
  let d := idx_source ix in
  let fuel := List.length (instance_table d) in
  let j := rootInstance d in
  match indexedAssembleFlops ix (fun _ => None) fuel j s with
  | Done t => snapshotIdentical s t && indexedFlopsComplete ix fuel j s
  | _ => false end.

Lemma indexedCheckNativeState_eq d s :
  indexedCheckNativeState (indexDesign d) s = checkNativeState d s.
Proof.
  unfold indexedCheckNativeState, checkNativeState. cbn zeta.
  change (idx_source (indexDesign d)) with d.
  rewrite indexedAssembleFlops_eq, indexedFlopsComplete_eq. reflexivity.
Qed.

Lemma indexedCheckNativeState_sound d ix (E : ix = indexDesign d) s :
  indexedCheckNativeState ix s = true -> FlopsFit d emptyEtrs (rootInstance d) s.
Proof. subst ix. rewrite indexedCheckNativeState_eq. apply checkNativeState_sound. Qed.

Definition indexedNativeBoundary d ix (E : ix = indexDesign d) : CheckedBoundary :=
  {| checked_boundary :=
       {| boundary_state := FlopsFit d emptyEtrs (rootInstance d);
          boundary_patch := UpdateFits d emptyEtrs (rootInstance d);
          boundary_preserves := trsT_flops_fit d emptyEtrs (rootInstance d) |};
     check_state := indexedCheckNativeState ix;
     check_state_sound := indexedCheckNativeState_sound d ix E |}.
