From Stdlib Require Import List Bool.
From Cyclith.Activation.Exec Require Import Deposit.
From Cyclith.Activation.Spec Require Import Address.
From Cyclith.Activation.Proofs Require Import Operands StorageLaws.
From Cyclith.Runtime Require Import Comb.CombBase Comb.CombFrame Comb.CombPartial
  Comb.OriginRoot Comb.EffectOrigin Comb.FlatOrder Comb.Publication Comb.CombOriginExternal.
Import ListNotations.

Lemma open_forall etrs root path :
  Forall (fun j => etrs j = None) (root::path) -> OpenPath etrs root path.
Proof.
  revert root. induction path; intros root O; inversion O; subst; split; auto.
Qed.

Lemma origin_protected d clocks h snapshot w e f s :
  StaticValid d -> WriteOrigin d h snapshot w ->
  (match write_address w with RootAt _ _ => False | _ => True end) ->
  EnvFits d (last (write_path w) (rootInstance d)) e ->
  (FlopsKey d (last (write_path w) (rootInstance d)) s \/
   InputKey d clocks (last (write_path w) (rootInstance d)) s) ->
  store e (write_address w) (write_value w) = Done f ->
  lookup e (InstanceSlot s) = lookup f (InstanceSlot s).
Proof.
  intros V O P E K S. destruct O; cbn [scoped write_address write_value write_path] in *.
  - eapply comb_continuous_partial_store; eassumption.
  - eapply comb_output_partial_store; eassumption.
  - contradiction.
  - eapply comb_process_extract_store; eassumption.
Qed.

Definition CutMatches (boxes : CombExternals) (etrs : EtrsState) :=
  forall j, boxes j = None <-> etrs j = None.

Section Frame.
Context (d : TypedDesign) (valid : StaticValid d) (clocks : list SymbolId)
        (boxes : CombExternals) (etrs : EtrsState)
        (mask : CutMatches boxes etrs) (root : etrs (rootInstance d) = None).
Let rt init := typedDesignRuntime d clocks boxes init.
Let fits := TreeFitsEtrs d etrs (rootInstance d).

Lemma origin_safe h snapshot w : fits snapshot -> WriteOrigin d h snapshot w ->
  Forall (fun j => boxes j = None) (write_path w) ->
  CombFrame.WriteSafe d etrs (rootInstance d) w /\ CombBase.WriteSafe d clocks etrs w.
Proof.
  intros F O X. assert (Open : Forall (fun j => etrs j=None) (rootInstance d::write_path w)).
  { constructor; [exact root|]. rewrite Forall_forall in X |- *. intros i I. apply mask, X, I. }
  split.
  - split; [now apply open_forall|]. destruct (write_address w) as [l [s|s]| |] eqn:A; auto.
    exact (proj1 (origin_root_safe d clocks etrs h snapshot w l s valid F Open O A)).
  - split; [exact Open|]. intros e f s v E K L S.
    destruct (write_address w) as [l k| |] eqn:A.
    + cbn [store] in S. apply next_done in S as [x [_ S]]. injection S as <-.
      rewrite lookup_other; [exact L|]. intro H. subst k.
      destruct (origin_root_safe d clocks etrs h snapshot w l s valid F Open O A) as [_ [N M]]. tauto.
    + rewrite <- A in S. rewrite <- (origin_protected d clocks h snapshot w e f s valid O
        ltac:(rewrite A; trivial) E ltac:(tauto) S). exact L.
    + rewrite <- A in S. rewrite <- (origin_protected d clocks h snapshot w e f s valid O
        ltac:(rewrite A; trivial) E ltac:(tauto) S). exact L.
Qed.

Lemma barrier_safe init a r : fits a -> RoundStep (rt init) a r -> exists ws,
  applyEffect a ws = Done (round_state r) /\
  Forall (CombFrame.WriteSafe d etrs (rootInstance d)) ws /\ Forall (CombBase.WriteSafe d clocks etrs) ws.
Proof.
  intros F B. destruct (barrier_writes _ _ _ _ _ _ B) as [ws [A [Rows _]]]. exists ws.
  split; [exact A|]. split; apply Forall_forall; intros w I;
    destruct (Rows w I) as [dr [h [xs [D [R M]]]]];
    destruct (driver_origin d valid clocks boxes h a dr xs w D R M) as [O P];
    exact (proj1 (origin_safe h a w F O P)) || exact (proj2 (origin_safe h a w F O P)).
Qed.

Theorem typed_round_fits init a r : fits a -> RoundStep (rt init) a r -> fits (round_state r).
Proof.
  intros F S. destruct (barrier_safe init a r F S) as [ws [A [Safe _]]].
  eapply applyEffect_tree_fits; eassumption.
Qed.

Theorem typed_chain_fits init a b : fits a -> chain (rt init) a b -> fits b.
Proof. intros F C. induction C; [assumption|eapply typed_round_fits; eassumption]. Qed.

Lemma descend_child p a j : descend (p ++ [j]) a =
  match descend p a with Some x => child x j | None => None end.
Proof.
  revert a. induction p as [|i p IH]; intros a; cbn [descend app].
  - destruct (child a j); reflexivity.
  - destruct (child a i); [apply IH|reflexivity].
Qed.

Theorem typed_round_opaque init a r p j : fits a -> RoundStep (rt init) a r ->
  boxes j <> None -> descend (p ++ [j]) (round_state r) = descend (p ++ [j]) a.
Proof.
  intros F S J. destruct (barrier_safe init a r F S) as [ws [A [Safe _]]].
  destruct (etrs j) eqn:U; [|exfalso; apply J,mask,U].
  eapply applyEffect_opaque; [exact Safe|rewrite last_last; exact U|exact A].
Qed.

Theorem typed_round_frame init inputs initial a b : CycleStateFit d clocks etrs inputs initial ->
  fits a -> Extends boxes initial a -> (exists r, RoundStep (rt init) a r /\ round_state r=b) ->
  fits b /\ Extends boxes initial b /\ SameSkeleton a b /\ OpaqueEqual boxes a b.
Proof.
  intros C F [L [T Q]] [r [S <-]].
  destruct (barrier_safe init a r F S) as [ws [A [Safe Base]]].
  assert (Shape : SameSkeleton a (round_state r)).
  { intro p. pose proof (applyEffect_skeleton _ _ _ A p) as H.
    split; intros N; destruct (descend p a) as [x|], (descend p (round_state r)) as [y|];
      try reflexivity; try discriminate.
    - destruct (proj2 H (ex_intro _ y eq_refl)) as [z Z]. discriminate.
    - destruct (proj1 H (ex_intro _ x eq_refl)) as [z Z]. discriminate. }
  assert (Opaque : OpaqueEqual boxes a (round_state r)).
  { intros p j x y _ J X Y. pose proof (typed_round_opaque init a r p j F S J) as H.
    now rewrite !descend_child,X,Y in H. }
  split; [eapply typed_round_fits; eassumption|]. split; [|auto].
  split.
  - eapply applyEffect_extends_initial; [exact C|exact F|exact L|exact Base| |exact A].
    intros w before after I. apply applyWrite_tree_fits. now apply (proj1 (Forall_forall _ _) Safe).
  - split; [intro p; specialize (T p); specialize (Shape p); tauto|].
    intros p j x y P J X Y. destruct (descend p a) as [z|] eqn:Z.
    + rewrite (Q p j x z P J X Z). exact (Opaque p j z y P J Z Y).
    + apply (proj2 (T p)) in Z. congruence.
Qed.
End Frame.

Theorem barrier_born d clocks boxes init a b p s v :
  (exists r, RoundStep (typedDesignRuntime d clocks boxes init) a r /\ round_state r=b) ->
  bindingAt a p s = None -> bindingAt b p s = Some v -> Emits d clocks boxes a p s v.
Proof.
  intros [r [S <-]] N V. destruct (barrier_writes _ _ _ _ _ _ S) as [ws [A [Rows Pub]]].
  unfold bindingAt in N,V. destruct (descend p (round_state r)) as [y|] eqn:Y; [|discriminate].
  destruct (proj2 (applyEffect_skeleton _ _ _ A p) (ex_intro _ y Y)) as [x X]. rewrite X in N.
  destruct (applyEffect_missing_origin _ _ _ _ _ _ _ A X Y N (ex_intro _ v V)) as [u [l I]].
  pose proof (Pub p l s u I) as U. unfold bindingAt in U. rewrite Y in U.
  assert (u=v) by congruence. subst u. destruct (Rows _ I) as [dr [h [xs [D [R M]]]]].
  exists dr,h,xs,l. auto.
Qed.
