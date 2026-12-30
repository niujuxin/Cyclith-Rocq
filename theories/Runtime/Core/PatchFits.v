From Stdlib Require Import List Bool FMapPositive.
Require Export Cyclith.Runtime.Core.Initial.
Require Import Cyclith.Activation.Proofs.StorageLaws.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Activation.Proofs.InstanceState.
Require Import Cyclith.Runtime.Core.PatchFitsBase.
Import ListNotations.

Definition LocalFlops d i m := forall k v,
  PositiveMap.find k (variables m) = Some v ->
  maskedFlopsKeyb d i (symbolOfKey k) = true /\
  canonicalMaskb d i (symbolOfKey k) v = true.

Inductive FlopsKeys (d : TypedDesign) (etrs : EtrsState)
    (i : InstanceId) (m : HMap) : Prop :=
| FlopsOpaque : forall valid, etrs i = Some valid -> boundary_state valid m -> FlopsKeys d etrs i m
| FlopsInline : etrs i = None -> LocalFlops d i m ->
    (forall j t, child m j = Some t ->
      (exists e, entry d i = Some e /\ In j (selected_children e)) /\ FlopsKeys d etrs j t) ->
    FlopsKeys d etrs i m.
Definition FlopsFit d etrs i m := TreeFitsEtrs d etrs i m /\ FlopsKeys d etrs i m.
Inductive UpdateFits (d : TypedDesign) (etrs : EtrsState)
    (i : InstanceId) (m : HMap) : Prop :=
| UpdateOpaque : forall valid, etrs i = Some valid -> boundary_patch valid m -> UpdateFits d etrs i m
| UpdateInline : etrs i = None -> EnvFits d i (enter m) -> LocalFlops d i m ->
    (forall j t, child m j = Some t ->
      (exists e, entry d i = Some e /\ In j (selected_children e)) /\ UpdateFits d etrs j t) ->
    UpdateFits d etrs i m.

Lemma localCanonicalCheck_sound d i m : localCanonicalCheck d i m = true -> LocalFlops d i m.
Proof.
  unfold localCanonicalCheck, localCanonicalb. rewrite andb_true_iff.
  intros [C M] k v V. split.
  - exact (proj1 (localCheck_present d i _ m k v C V)).
  - rewrite forallb_forall in M. apply PositiveMap.elements_correct in V.
    exact (M (k,v) V).
Qed.

Lemma trsT_local d i s u :
  LocalFlops d i s -> LocalFlops d i u -> LocalFlops d i (trsT s u).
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
    + apply FlopsInline; [exact B|now apply trsT_local|].
      intros j t T. split.
      * exists e. split; [exact Entry|]. apply Shape. eauto.
      * exact (proj2 (Rec j t T)).
Qed.

Lemma checked_flops_env d i m :
  localCanonicalCheck d i m = true -> EnvFits d i (enter m).
Proof.
  intros C. apply andb_true_iff in C as [C Canon]. intros [s|s] v V.
  - change (PositiveMap.find (symbolKey s) (variables m) = Some v) in V.
    destruct (localCheck_present _ _ _ _ _ _ C V) as [A [decl [l [D [L F]]]]].
    assert (K : symbolOfKey (symbolKey s) = s).
    { apply symbolKey_inj. apply symbolOfKey_inverse. }
    rewrite K in D, A. unfold maskedFlopsKeyb, flopsKeybIndexed in A.
    rewrite symbolMap_lookup in A. rewrite D in A.
    apply andb_true_iff in A as [_ A].
    destruct (symbol_owner decl) as [j|j|j|j] eqn:O;
      destruct (symbol_lifetime decl) eqn:T;
      destruct (value_role decl) eqn:R; try discriminate;
      apply sameInstance_exact in A; subst j.
    all: exists l; split; [|exact F].
    all: exists s, decl; split; [exact D|].
    all: split; [|exact L].
    all: unfold slotOf; rewrite O, R; destruct (instance_id_eq_dec _ _); congruence.
  - change (PositiveMap.find (symbolKey s) (PositiveMap.empty Value) = Some v) in V.
    rewrite PositiveMap.gempty in V. discriminate.
Qed.

Theorem assembleMaskedFlops_sound d external n i old m :
  assembleMaskedFlops d (checkedRecognizers external) n i old = Done m ->
  FlopsFit d (checkedStates external) i m.
Proof.
  revert i old m. induction n as [|n IH]; intros i old m;
    cbn [assembleMaskedFlops assembleMaskedFlopsWith]; unfold checkedRecognizers at 1;
    destruct (external i) as [valid|] eqn:B; cbn [option_map].
  - destruct (check_state valid old) eqn:V; [|discriminate]. intros [= <-].
    split; [eapply FitsOpaque|eapply FlopsOpaque];
      try (unfold checkedStates; rewrite B; reflexivity);
      exact (check_state_sound valid old V).
  - discriminate.
  - destruct (check_state valid old) eqn:V; [|discriminate]. intros [= <-].
    split; [eapply FitsOpaque|eapply FlopsOpaque];
      try (unfold checkedStates; rewrite B; reflexivity);
      exact (check_state_sound valid old V).
  - destruct (entry d i) as [e|] eqn:E; [|discriminate].
    destruct (_ && _) eqn:C; [|discriminate].
    apply andb_true_iff in C as [C Allowed].
    set (f := fun j => match checkedRecognizers external j with
      | Some _ => match child old j with
        | None => Invalid
        | Some h => assembleMaskedFlops d (checkedRecognizers external) n j h end
      | None => assembleMaskedFlops d (checkedRecognizers external) n j
          (match child old j with Some t => t | None => emptyTree end)
      end).
    change ((take children <- collect (fun j => take t <- f j; Done (j,t)) (selected_children e);
      Done (fold_right (fun jt m => install m (fst jt) (snd jt))
        (Node (variables old) (PositiveMap.empty HMap)) children)) = Done m ->
        FlopsFit d (checkedStates external) i m).
    destruct (collect _ _) as [ts| | | |] eqn:Ts; try discriminate.
    intros [= <-].
    pose proof (collect_tree_boundary _ _ _ Ts) as [A [Children Present]].
    assert (Rec : forall j t, child
      (fold_right (fun jt m => install m (fst jt) (snd jt)) emptyTree ts) j = Some t ->
      FlopsFit d (checkedStates external) j t).
    { intros j t T. apply Present in T. subst f.
      cbn beta in T. destruct (checkedRecognizers external j), (child old j); try discriminate;
        eapply IH; exact T. }
    assert (Shape : forall vs,
      fold_right (fun jt m => install m (fst jt) (snd jt))
        (Node vs (PositiveMap.empty HMap)) ts =
      save (fold_right (fun jt m => install m (fst jt) (snd jt)) emptyTree ts)
        (Build_Env vs (PositiveMap.empty Value))).
    { intro vs. clear A Children Present Rec Ts.
      induction ts as [|[j t] ts IHT]; cbn [fold_right fst snd]; [reflexivity|].
      rewrite IHT. destruct (fold_right
        (fun jt m => install m (fst jt) (snd jt)) emptyTree ts). reflexivity. }
    rewrite Shape.
    assert (Env : EnvFits d i (enter (save
      (fold_right (fun jt m => install m (fst jt) (snd jt)) emptyTree ts)
      (Build_Env (variables old) (PositiveMap.empty Value))))).
    { rewrite enter_save. exact (checked_flops_env d i old C). }
    assert (NoneAt : checkedStates external i = None) by (unfold checkedStates; now rewrite B).
    split.
    + eapply FitsInline; [exact NoneAt|exact E|exact Env| |].
      * intro j. setoid_rewrite child_save. apply Children.
      * intros j t T. rewrite child_save in T. exact (proj1 (Rec j t T)).
    + apply FlopsInline; [exact NoneAt| |].
      * intros k v V. apply (localCanonicalCheck_sound d i old C k v).
        destruct (fold_right (fun jt m => install m (fst jt) (snd jt)) emptyTree ts).
        exact V.
      * intros j t T. rewrite child_save in T. split.
        -- exists e. split; [exact E|]. apply Children. eauto.
        -- exact (proj2 (Rec j t T)).
Qed.
