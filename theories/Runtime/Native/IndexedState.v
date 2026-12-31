From Stdlib Require Import List Bool FMapPositive SetoidList.
From Cyclith.Runtime.Core Require Export FastInitial PatchFits.
From Cyclith.Runtime.Native Require Export NativeMTrs.
From Cyclith.Runtime.Cycle Require Export MaskedMTrs.
Import ListNotations.

Lemma symbolOfKey_symbolKey s : symbolOfKey (symbolKey s) = s.
Proof. unfold symbolOfKey, symbolKey. destruct s. now rewrite N.pos_pred_succ. Qed.

Lemma table_lookup_some_in {I A} (dec : forall i j : I, {i = j} + {i <> j})
    (xs : list (I * A)) i v :
  table_lookup dec i xs = Some v -> In (i, v) xs.
Proof.
  induction xs as [|[k x] xs IH]; cbn [table_lookup]; [discriminate|].
  destruct (dec i k) as [->|D].
  - intro H. injection H as <-. now left.
  - intro H. right. now apply IH.
Qed.

Definition indexedMaskedFlopsComplete (ix : DesignIndex) :=
  fix go fuel j (s : HMap) : bool :=
  match fuel, ixInstance ix j with
  | S n, Some e =>
      forallb (fun kv =>
        let sym := symbolOfKey (fst kv) in
        if indexedMaskedFlopsKeyb ix j sym then
          match lookup (enter s) (InstanceSlot sym) with Some _ => true | _ => false end
        else true) (PositiveMap.elements (idx_edge ix j)) &&
      forallb (fun k => match child s k with
        | None => false | Some t => go n k t end) (selected_children e)
  | _, _ => false end.

Lemma indexedMaskedFlopsComplete_eq d n j s :
  indexedMaskedFlopsComplete (indexDesign d) n j s = maskedFlopsComplete d n j s.
Proof.
  revert j s. induction n as [|n IH]; intros j s;
    cbn [indexedMaskedFlopsComplete maskedFlopsComplete flopsCompleteWith]; [reflexivity|].
  rewrite ixInstance_eq. fold (entry d j).
  destruct (entry d j) as [e|]; [|reflexivity].
  f_equal.
  - apply Bool.eq_true_iff_eq. rewrite !forallb_forall. split.
    + intros H row Hrow.
      change (flopsKeybIndexed (symbolMap (symbol_table d)) (PositiveMap.empty unit)
        (edgeWrittenMap d j) j (fst row)) with (maskedFlopsKeyb d j (fst row)).
      destruct (maskedFlopsKeyb d j (fst row)) eqn:K; [|reflexivity].
      assert (W : writtenb (idx_edge (indexDesign d) j) (fst row) = true).
      { rewrite idx_edge_eq.
        unfold maskedFlopsKeyb, flopsKeybIndexed in K.
        apply andb_true_iff in K as [K _]. apply andb_true_iff in K as [W _]. exact W. }
      unfold writtenb in W.
      destruct (PositiveMap.find (symbolKey (fst row)) (idx_edge (indexDesign d) j))
        as [u|] eqn:F; [|discriminate].
      apply PositiveMap.find_2, PositiveMap.elements_1, InA_alt in F.
      destruct F as [[k' u'] [[Ek Eu] Hin]]. cbn in Ek, Eu. red in Ek. subst k'.
      specialize (H (symbolKey (fst row), u') Hin). cbn [fst] in H.
      rewrite symbolOfKey_symbolKey, indexedMaskedFlopsKeyb_eq, K in H. exact H.
    + intros H [k u] Hkv. cbn [fst].
      destruct (indexedMaskedFlopsKeyb (indexDesign d) j (symbolOfKey k)) eqn:K; [|reflexivity].
      rewrite indexedMaskedFlopsKeyb_eq in K.
      pose proof K as K'.
      unfold maskedFlopsKeyb, flopsKeybIndexed in K'.
      apply andb_true_iff in K' as [_ S].
      destruct (PositiveMap.find (symbolKey (symbolOfKey k)) (symbolMap (symbol_table d)))
        as [decl|] eqn:FS; [|discriminate].
      rewrite symbolMap_lookup in FS.
      apply table_lookup_some_in in FS.
      specialize (H (symbolOfKey k, decl) FS). cbn [fst] in H.
      change (flopsKeybIndexed (symbolMap (symbol_table d)) (PositiveMap.empty unit)
        (edgeWrittenMap d j) j (symbolOfKey k)) with (maskedFlopsKeyb d j (symbolOfKey k)) in H.
      rewrite K in H. exact H.
  - apply initial_forallb_ext. intro k.
    destruct (child s k); [apply IH|reflexivity].
Qed.

Definition indexedCheckMaskedNativeState (ix : DesignIndex) : HMap -> bool :=
  let mi := buildMaskIndex ix in
  let d := idx_source ix in
  let fuel := List.length (instance_table d) in
  let j := rootInstance d in
  fun (s : HMap) =>
    match indexedAssembleMaskedFlops mi (fun _ => None) fuel j s with
    | Done t => snapshotIdentical s t && indexedMaskedFlopsComplete ix fuel j s
    | _ => false end.

Lemma indexedCheckMaskedNativeState_eq d s :
  indexedCheckMaskedNativeState (indexDesign d) s = checkMaskedNativeState d s.
Proof.
  unfold indexedCheckMaskedNativeState, checkMaskedNativeState. cbn zeta beta.
  change (idx_source (indexDesign d)) with d.
  rewrite indexedAssembleMaskedFlops_eq, indexedMaskedFlopsComplete_eq. reflexivity.
Qed.

Lemma indexedCheckMaskedNativeState_sound d ix (E : ix = indexDesign d) s :
  indexedCheckMaskedNativeState ix s = true -> PatchFits.FlopsFit d emptyEtrs (rootInstance d) s.
Proof.
  subst ix. rewrite indexedCheckMaskedNativeState_eq. apply checkMaskedNativeState_sound.
Qed.

Definition indexedNativeBoundary d ix (E : ix = indexDesign d) : CheckedBoundary :=
  {| checked_boundary :=
       {| boundary_state := PatchFits.FlopsFit d emptyEtrs (rootInstance d);
          boundary_patch := PatchFits.UpdateFits d emptyEtrs (rootInstance d);
          boundary_preserves := PatchFits.trsT_flops_fit d emptyEtrs (rootInstance d) |};
     check_state := indexedCheckMaskedNativeState ix;
     check_state_sound := indexedCheckMaskedNativeState_sound d ix E |}.
