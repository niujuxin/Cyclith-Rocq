From Stdlib Require Import List Bool FMapPositive Sorting.Permutation.
Require Export Cyclith.Runtime.Edge.EdgePhase.
Require Import Cyclith.Runtime.Core.PatchFits.
Require Import Cyclith.Activation.Proofs.StorageLaws.
Require Import Cyclith.Activation.Spec.Storage.
Require Import Cyclith.Runtime.Core.Result.
Require Import Cyclith.IR.IR.
Import ListNotations.

Lemma aggregate_inv {A} (rs : list (Result A)) xs :
  aggregate rs = Done xs -> rs = map Done xs.
Proof.
  revert xs. induction rs as [|r rs IH]; intros xs H; cbn in H.
  - inversion H. reflexivity.
  - destruct r; destruct (aggregate rs) eqn:E; cbn in H; try discriminate.
    inversion H; subst. cbn. f_equal. now apply IH.
Qed.

Lemma edgeLocal_checked d owner height snapshot update :
  edgeLocal d owner height snapshot = Done update -> localCanonicalCheck d owner update = true.
Proof.
  unfold edgeLocal, edgeLocalWith.
  destruct (aggregate _) as [effects| | | |]; cbn; try discriminate.
  destruct (replayEffects _ _ _) as [after| | | |]; cbn; try discriminate.
  apply projectPersistent_checked.
Qed.

Lemma edgeLocal_noChildren d owner height snapshot update :
  edgeLocal d owner height snapshot = Done update ->
  forall j, child update j = None.
Proof.
  unfold edgeLocal, edgeLocalWith, projectPersistent.
  destruct (aggregate _) as [effects| | | |]; cbn; try discriminate.
  destruct (replayEffects _ _ _) as [after| | | |]; cbn; try discriminate.
  destruct (projectPersistentRows _ _ _ _) as [vs| | | |]; cbn; try discriminate.
  destruct (localCanonicalCheck _ _ _); try discriminate.
  intros [= <-] j. apply PositiveMap.gempty.
Qed.

Lemma edgeInstall_variables here children :
  variables (fold_right (fun p t => install t (fst p) (snd p)) here children) = variables here.
Proof. induction children as [|[j t] rest IH]; cbn; [reflexivity|]. now rewrite variables_install. Qed.

Lemma edgeInstall_child here children j t :
  child here j = None ->
  child (fold_right (fun p tree => install tree (fst p) (snd p)) here children) j = Some t ->
  In (j,t) children.
Proof.
  induction children as [|[k v] rest IH]; cbn; intros Empty H; [congruence|].
  destruct (instance_id_eq_dec k j) as [->|D].
  - rewrite child_install in H. inversion H; subst. now left.
  - rewrite sibling in H by exact D. right. now apply IH.
Qed.

Theorem edgeTree_updateFits d external etrs :
  (forall i, external i = None -> etrs i = None) ->
  (forall i result update, external i = Some result -> result = Done update ->
    exists valid, etrs i = Some valid /\ boundary_patch valid update) ->
  forall fuel height owner snapshot update,
    edgeTree d external fuel height owner snapshot = Done update ->
    UpdateFits d etrs owner update.
Proof.
  intros Native Opaque fuel. induction fuel as [|n IH]; intros height owner snapshot update;
    cbn [edgeTree]; destruct (external owner) as [result|] eqn:X.
  - intro H. destruct (Opaque owner result update X H) as [valid [V P]].
    now apply (UpdateOpaque d etrs owner update valid).
  - discriminate.
  - intro H. destruct (Opaque owner result update X H) as [valid [V P]].
    now apply (UpdateOpaque d etrs owner update valid).
  - destruct (entry d owner) as [occ|] eqn:E; [|discriminate].
    set (f := fun j => take sub <- partialChild snapshot j;
      take u <- edgeTree d external n height j sub; Done (j,u)).
    change ((take updates <- aggregate
      ((take u <- edgeLocal d owner height snapshot; Done (owner,u)) ::
        map f (selected_children occ));
      match updates with [] => Invalid | (_,here)::below =>
        Done (fold_right (fun p tree => install tree (fst p) (snd p)) here below) end)
      = Done update -> UpdateFits d etrs owner update).
    destruct (aggregate _) as [updates| | | |] eqn:A; cbn; try discriminate.
    apply aggregate_inv in A.
    destruct updates as [|[i here] below]; [discriminate|].
    inversion A as [[Head Tail]].
    destruct (edgeLocal d owner height snapshot) as [local| | | |] eqn:L;
      cbn in Head; try discriminate. inversion Head; subst i local.
    intros [= <-].
    assert (C := edgeLocal_checked _ _ _ _ _ L).
    assert (Vars := edgeInstall_variables here below).
    apply UpdateInline.
    + now apply Native.
    + unfold enter. rewrite Vars. now apply checked_flops_env.
    + intros k v V. rewrite Vars in V. exact (localCanonicalCheck_sound _ _ _ C k v V).
    + intros j t T.
      assert (In (j,t) below) as InBelow.
      { eapply edgeInstall_child; [exact (edgeLocal_noChildren _ _ _ _ _ L j)|exact T]. }
      assert (In (Done (j,t)) (map f (selected_children occ))) as InMap.
      { rewrite Tail. now apply in_map. }
      apply in_map_iff in InMap as [k [K Member]].
      unfold f in K.
      destruct (partialChild snapshot k) as [sub| | | |] eqn:S; cbn in K; try discriminate.
      destruct (edgeTree d external n height k sub) as [u| | | |] eqn:U;
        cbn in K; try discriminate. inversion K; subst k u.
      split; [exists occ; auto|]. now apply (IH height j sub t).
Qed.

Theorem edgeTree_trsT_preserves d external etrs fuel height owner snapshot update old :
  (forall i, external i = None -> etrs i = None) ->
  (forall i result patch, external i = Some result -> result = Done patch ->
    exists valid, etrs i = Some valid /\ boundary_patch valid patch) ->
  FlopsFit d etrs owner old ->
  edgeTree d external fuel height owner snapshot = Done update ->
  FlopsFit d etrs owner (trsT old update).
Proof.
  intros N O F H. eapply trsT_flops_fit; [exact F|].
  eapply edgeTree_updateFits; eauto.
Qed.

Theorem edgeLocalWith_success_permutation d owner height snapshot ps qs u v :
  Permutation ps qs ->
  edgeLocalWith d owner height snapshot ps = Done u ->
  edgeLocalWith d owner height snapshot qs = Done v -> u = v.
Proof.
  intros P. unfold edgeLocalWith.
  destruct (aggregate (map (isolatedEdge d height (partialEnter snapshot)) ps))
    as [es| | | |] eqn:E; cbn; try discriminate.
  destruct (aggregate (map (isolatedEdge d height (partialEnter snapshot)) qs))
    as [fs| | | |] eqn:F; cbn; try discriminate.
  apply aggregate_inv in E,F.
  pose proof (Permutation_map (isolatedEdge d height (partialEnter snapshot)) P) as Q.
  rewrite E,F in Q.
  assert (Unwrap : forall zs : list EdgeEffect,
    flat_map (fun r : Result EdgeEffect => match r with Done e => [e] | _ => [] end)
      (map Done zs) = zs).
  { intro zs. induction zs; cbn; congruence. }
  pose proof (Permutation_flat_map (fun r : Result EdgeEffect =>
    match r with Done e => [e] | _ => [] end) Q) as R.
  rewrite !Unwrap in R.
  rewrite (replayEffects_permutation d (partialEnter snapshot) es fs R).
  congruence.
Qed.
