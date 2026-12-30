From Stdlib Require Import List Bool FMapPositive Sorting.Permutation.
Require Export Cyclith.Runtime.Comb.ConcreteComb.
Require Import Cyclith.Runtime.Comb.ScopedEffects.
Require Import Cyclith.Runtime.Comb.CombCanonical.
Import ListNotations.

Definition pathExists path tree := exists node, descend path tree = Some node.
Definition sameSkeleton a b := forall path, pathExists path a <-> pathExists path b.
Definition pathPrefix (prefix path : list InstanceId) := exists suffix, path = prefix ++ suffix.

Lemma child_install_same tree i sub : HMap.child (install tree i sub) i = Some sub.
Proof. destruct tree; cbn [HMap.child install]. apply PositiveMap.gss. Qed.
Lemma child_install_other tree i j sub : i <> j ->
  HMap.child (install tree i sub) j = HMap.child tree j.
Proof.
  intro D. destruct tree; cbn [HMap.child install]. apply PositiveMap.gso.
  intro E. apply D. destruct i as [x],j as [y].
  unfold instanceKey in E. apply (f_equal Pos.pred_N) in E.
  rewrite !N.pos_pred_succ in E. congruence.
Qed.
Lemma save_nonempty_path tree e i rest :
  descend (i::rest) (save tree e) = descend (i::rest) tree.
Proof. destruct tree; reflexivity. Qed.
Lemma save_skeleton tree e : sameSkeleton tree (save tree e).
Proof.
  intros [|i rest]; unfold pathExists; cbn [descend];
    [split; intros; eexists; reflexivity|].
  destruct tree; reflexivity.
Qed.
Lemma sameSkeleton_refl tree : sameSkeleton tree tree.
Proof. firstorder. Qed.
Lemma sameSkeleton_trans a b c :
  sameSkeleton a b -> sameSkeleton b c -> sameSkeleton a c.
Proof. intros A B path. rewrite (A path). apply B. Qed.

Lemma updateAt_save_skeleton path tree e after :
  updateAt path (fun node => Done (save node e)) tree = Done after ->
  sameSkeleton tree after.
Proof.
  revert tree after. induction path as [|i path IH]; intros tree after U.
  - cbn [updateAt] in U. inversion U; subst. apply save_skeleton.
  - cbn [updateAt] in U.
    destruct (HMap.child tree i) as [sub|] eqn:C; cbn [require next] in U;
      [|discriminate].
    destruct (updateAt path (fun node => Done (save node e)) sub)
      as [mid| | | |] eqn:M; cbn [next] in U; try discriminate.
    inversion U; subst after. specialize (IH _ _ M).
    intros [|j rest]; unfold pathExists; cbn [descend].
    + split; intros; eexists; reflexivity.
    + destruct (instance_id_eq_dec i j) as [E|D].
      * subst j. rewrite C,child_install_same. apply IH.
      * rewrite child_install_other by exact D. reflexivity.
Qed.

(** A save above an opaque boundary changes only the ancestor's own values,
    not its child. Only writes located at or below the boundary are excluded. *)
Lemma updateAt_save_outside path tree e after opaque :
  updateAt path (fun node => Done (save node e)) tree = Done after ->
  ~ pathPrefix opaque path -> descend opaque after = descend opaque tree.
Proof.
  revert tree after opaque. induction path as [|i path IH]; intros tree after opaque U O.
  - cbn [updateAt] in U. inversion U; subst.
    destruct opaque as [|j rest].
    + exfalso. apply O. exists []; reflexivity.
    + apply save_nonempty_path.
  - cbn [updateAt] in U.
    destruct (HMap.child tree i) as [sub|] eqn:C; cbn [require next] in U;
      [|discriminate].
    destruct (updateAt path (fun node => Done (save node e)) sub)
      as [mid| | | |] eqn:M; cbn [next] in U; try discriminate.
    inversion U; subst after.
    destruct opaque as [|j rest].
    + exfalso. apply O. exists (i::path); reflexivity.
    + cbn [descend]. destruct (instance_id_eq_dec i j) as [E|D].
      * subst j. rewrite child_install_same,C.
        apply (IH _ _ _ M). intros [suffix P]. apply O.
        exists suffix. cbn. now rewrite P.
      * rewrite child_install_other by exact D. reflexivity.
Qed.

Lemma savePartialNode_data path snap env after :
  savePartialNode path snap env = Done after ->
  updateAt path (fun node => Done (save node (partialData env))) (treeData snap) =
    Done (treeData after).
Proof.
  unfold savePartialNode.
  destruct (updateAt path _ _) as [mid| | | |] eqn:M;
    cbn [next]; try discriminate.
  intro E; inversion E; subst. reflexivity.
Qed.
Theorem applyWrite_skeleton d snap w after :
  Publication.applyWrite d snap w = Done after ->
  sameSkeleton (treeData snap) (treeData after).
Proof.
  unfold Publication.applyWrite. destruct (partialNode (write_path w) snap) as [env| | | |];
    cbn [next]; try discriminate.
  destruct (store d env (write_address w) (write_value w)) as [mid| | | |];
    cbn [next]; try discriminate.
  intro S. apply savePartialNode_data in S.
  eapply updateAt_save_skeleton; exact S.
Qed.
Theorem applyWrite_opaque_frame d snap w after opaque :
  Publication.applyWrite d snap w = Done after -> ~ pathPrefix opaque (write_path w) ->
  descend opaque (treeData after) = descend opaque (treeData snap).
Proof.
  unfold Publication.applyWrite. destruct (partialNode (write_path w) snap) as [env| | | |];
    cbn [next]; try discriminate.
  destruct (store d env (write_address w) (write_value w)) as [mid| | | |];
    cbn [next]; try discriminate.
  intro S. apply savePartialNode_data in S.
  eapply updateAt_save_outside; exact S.
Qed.
Theorem applyEffect_skeleton d snap ws after :
  Publication.applyEffect d snap ws = Done after ->
  sameSkeleton (treeData snap) (treeData after).
Proof.
  revert snap after. induction ws as [|w ws IH]; intros snap after S;
    cbn [Publication.applyEffect] in S.
  - inversion S; subst. apply sameSkeleton_refl.
  - destruct (Publication.applyWrite d snap w) as [mid| | | |] eqn:W;
      cbn [next] in S; try discriminate.
    eapply sameSkeleton_trans; [eapply applyWrite_skeleton; exact W|].
    now apply IH.
Qed.
Theorem applyEffect_opaque_frame d snap ws after opaque :
  Publication.applyEffect d snap ws = Done after ->
  (forall w, In w ws -> ~ pathPrefix opaque (write_path w)) ->
  descend opaque (treeData after) = descend opaque (treeData snap).
Proof.
  revert snap after. induction ws as [|w ws IH]; intros snap after S O;
    cbn [Publication.applyEffect] in S.
  - inversion S; reflexivity.
  - destruct (Publication.applyWrite d snap w) as [mid| | | |] eqn:W;
      cbn [next] in S; try discriminate.
    rewrite (IH _ _ S) by (intros; apply O; now right).
    eapply applyWrite_opaque_frame; [exact W|apply O; now left].
Qed.

(** Successful publication either applies the canonical permutation of the
    actual driver logs, or returns the original snapshot unchanged. *)
Lemma mergeEffects_frame_cases d snap es after :
  Publication.mergeEffects d snap es = Done after ->
  after = snap \/ exists ws, Permutation (concat es) ws /\
    Publication.applyEffect d snap ws = Done after.
Proof.
  unfold Publication.mergeEffects.
  destruct (Publication.mergeEffectsUnchecked d snap es) as [mid| | | |] eqn:M;
    cbn [next]; try discriminate.
  destruct (informationCheckAt (treeDepth (treeData snap)) [] snap mid);
    [|discriminate].
  destruct (Nat.ltb (knownCount snap) (knownCount mid)).
  - intro E; inversion E; subst mid. right.
    unfold Publication.mergeEffectsUnchecked in M.
    destruct (disjointEffects (canonicalEffects es)); [|discriminate].
    destruct (hardErrors (map (Publication.applyWrite d snap) (concat (canonicalEffects es))))
      as [|[|[|n]]]; cbn [raiseHard] in M; try discriminate.
    exists (concat (canonicalEffects es)). split; [|exact M].
    apply Permutation_flat_map, canonicalEffects_permutation.
  - destruct (informationCheckAt (treeDepth (treeData mid)) [] mid snap);
      [|discriminate]. intro E; inversion E; now left.
Qed.
Theorem mergeEffects_skeleton d snap es after :
  Publication.mergeEffects d snap es = Done after ->
  sameSkeleton (treeData snap) (treeData after).
Proof.
  intro M. apply mergeEffects_frame_cases in M as [->|[ws [P W]]].
  - apply sameSkeleton_refl.
  - eapply applyEffect_skeleton; exact W.
Qed.
Theorem mergeEffects_opaque_frame d snap es after opaque :
  Publication.mergeEffects d snap es = Done after ->
  (forall w, In w (concat es) -> ~ pathPrefix opaque (write_path w)) ->
  descend opaque (treeData after) = descend opaque (treeData snap).
Proof.
  intros M O. apply mergeEffects_frame_cases in M as [->|[ws [P W]]]; auto.
  eapply applyEffect_opaque_frame; [exact W|].
  intros w I. apply O. eapply Permutation_in; [apply Permutation_sym; exact P|exact I].
Qed.
Theorem round_skeleton d clocks etrs height snap after p :
  round d clocks etrs height snap = Done (after,p) ->
  sameSkeleton (treeData snap) (treeData after).
Proof.
  intro R. apply finishRound_successful_merge in R.
  eapply mergeEffects_skeleton; exact R.
Qed.
Theorem round_opaque_frame d clocks etrs height snap after p opaque :
  round d clocks etrs height snap = Done (after,p) ->
  (forall w, In w (concat (effects
    (map (fun driver => runDriver d clocks etrs height driver snap)
      (enumerateDrivers d clocks (selectedExternal etrs))))) ->
    ~ pathPrefix opaque (write_path w)) ->
  descend opaque (treeData after) = descend opaque (treeData snap).
Proof.
  intro R. apply finishRound_successful_merge in R.
  eapply mergeEffects_opaque_frame; exact R.
Qed.
Theorem concreteReachable_skeleton d clocks etrs height initial after :
  Reachable (round d clocks etrs height) initial after ->
  sameSkeleton (treeData initial) (treeData after).
Proof.
  intro R. induction R.
  - apply sameSkeleton_refl.
  - eapply sameSkeleton_trans; [exact IHR|]. eapply round_skeleton; exact H.
Qed.
