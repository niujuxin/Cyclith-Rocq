From Stdlib Require Import List Bool FMapPositive.
Require Export Cyclith.Runtime.Core.InitialBase.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Activation.Proofs.InstanceState.
Import ListNotations.

Lemma trsT_env_fits d i s u :
  EnvFits d i (enter s) -> EnvFits d i (enter u) ->
  EnvFits d i (enter (trsT s u)).
Proof.
  intros S U. pose proof (overlay_env_fits d i s u S U) as H.
  destruct s, u. exact H.
Qed.

Lemma trsT_keys_within allowed s u :
  KeysWithin allowed s -> KeysWithin allowed u ->
  KeysWithin allowed (trsT s u).
Proof.
  intros S U k v V. rewrite trsT_variables in V.
  destruct (PositiveMap.find k (variables u)) eqn:E.
  - inversion V; subst. now apply (U k v).
  - now apply (S k v).
Qed.

Theorem trsT_flops_fit d etrs i s u :
  FlopsFit d etrs i s -> UpdateFits d etrs i u ->
  FlopsFit d etrs i (trsT s u).
Proof.
  intros [Tree Keys]. revert u Keys.
  induction Tree as [i s valid B State|i s B e Entry Env Children Sub IH];
    intros u Keys Update.
  - inversion Update as [valid' B' Patch|B' Env' Keys' Sub']; subst;
      try congruence.
    assert (valid' = valid) by congruence. subst valid'.
    split; [eapply FitsOpaque|eapply FlopsOpaque];
      [exact B|eapply boundary_preserves; eauto|exact B|eapply boundary_preserves; eauto].
  - inversion Keys as [valid B' State|B' Local ChildKeys]; subst; try congruence.
    inversion Update as [valid BU Patch|BU Env' Local' ChildUpdates]; subst;
      try congruence.
    assert (Shape : forall j,
      In j (selected_children e) <-> exists t, child (trsT s u) j = Some t).
    { intro j. rewrite trsT_child. destruct (child u j) as [v|] eqn:U.
      - destruct (ChildUpdates j v U) as [[e' [E J]] _].
        assert (e' = e) by congruence. subst e'. split; [eauto|auto].
      - apply Children. }
    assert (Rec : forall j t, child (trsT s u) j = Some t ->
      FlopsFit d etrs j t).
    { intros j t T. rewrite trsT_child in T.
      destruct (child u j) as [v|] eqn:U.
      - destruct (ChildUpdates j v U) as [[e' [E J]] Fit].
        assert (e' = e) by congruence. subst e'.
        destruct (proj1 (Children j) J) as [old Old].
        rewrite Old in T. inversion T; subst t.
        apply (IH j old Old v (proj2 (ChildKeys j old Old)) Fit).
      - exact (conj (Sub j t T) (proj2 (ChildKeys j t T))). }
    split.
    + eapply FitsInline; [exact B|exact Entry| |exact Shape|].
      * now apply trsT_env_fits.
      * intros j t T. exact (proj1 (Rec j t T)).
    + apply FlopsInline; [exact B|now apply trsT_keys_within|].
      intros j t T. split.
      * exists e. split; [exact Entry|]. apply Shape. eauto.
      * exact (proj2 (Rec j t T)).
Qed.

(* On a leaf, successful assembly validates the raw fixture itself: there
   are no missing child skeletons for assembly to supply. *)
Theorem assembleFlops_leaf_raw_fit d n i s assembled e :
  entry d i = Some e -> selected_children e = [] ->
  assembleFlops d (fun _ => None) n i s = Done assembled ->
  FlopsFit d emptyEtrs i s.
Proof.
  intros Entry Leaf. destruct n as [|n]; [discriminate|].
  cbn [assembleFlops assembleFlopsWith]. rewrite Entry.
  destruct (_ && _) eqn:C; [|discriminate].
  apply andb_true_iff in C as [Local Allowed].
  assert (NoChild : forall j, child s j = None).
  { intros j. destruct s as [vs cs]. unfold child.
    destruct (PositiveMap.find (instanceKey j) cs) as [t|] eqn:T; [|reflexivity].
    apply PositiveMap.elements_correct in T.
    rewrite forallb_forall in Allowed.
    specialize (Allowed (instanceKey j, t) T). cbn in Allowed.
    rewrite Leaf in Allowed. discriminate. }
  intro Success. split.
  - eapply FitsInline; [reflexivity|exact Entry|now apply checked_flops_env| |].
    + intro j. rewrite Leaf, NoChild. split; [contradiction|].
      intros [t T]. discriminate.
    + intros j t T. rewrite NoChild in T. discriminate.
  - apply FlopsInline; [reflexivity|now apply checked_flops_keys|].
    intros j t T. rewrite NoChild in T. discriminate.
Qed.

Corollary assembleFlops_leaf_root_raw_fit d n s assembled e :
  entry d (rootInstance d) = Some e -> selected_children e = [] ->
  assembleFlops d (fun _ => None) n (rootInstance d) s = Done assembled ->
  FlopsFit d emptyEtrs (rootInstance d) s.
Proof. apply assembleFlops_leaf_raw_fit. Qed.
