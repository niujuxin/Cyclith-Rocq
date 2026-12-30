From Stdlib Require Import List Bool Arith Lia.
Require Export Cyclith.Runtime.Comb.CombOriginExternal.
Require Import Cyclith.Runtime.Core.InitialBase.
Import ListNotations.

Lemma enumeratedBody_complete d clocks external owner e body fuel path :
  entry d owner = Some e -> EnumeratedBody d clocks external owner e body ->
  In {| driver_path := path; driver_body := body |}
    (enumerateAt d clocks external (S fuel) path owner).
Proof.
  intros E B. cbn [enumerateAt]. rewrite E. apply in_app_iff.
  inversion B; subst.
  - left. apply in_map. apply in_flat_map. exists (ContinuousItem c).
    split; [assumption|now left].
  - left. apply in_map. apply in_flat_map. exists (ProcessItem id).
    split; [assumption|]. rewrite H0,H1. now left.
  - right. apply in_flat_map. exists child. split; [assumption|].
    rewrite H0. apply in_app_iff. left. apply in_map.
    rewrite H1. apply in_flat_map. exists a. auto.
  - right. apply in_flat_map. exists child. split; [assumption|].
    rewrite H0. now left.
Qed.

Lemma enumerateAt_path_complete d clocks external path owner :
  EnumerationPath d external path owner ->
  forall fuel e body, length path < fuel -> entry d owner = Some e ->
  EnumeratedBody d clocks external owner e body ->
  In {| driver_path := path; driver_body := body |}
    (enumerateAt d clocks external fuel [] (rootInstance d)).
Proof.
  intro P. induction P as [|path owner e child P IH E C X].
  - intros [|fuel] sub body L S B; [cbn in L; lia|].
    now apply enumeratedBody_complete with (e:=sub).
  - (* First obtain a general prefix embedding, below. *)
    intros fuel sub body L S B.
    assert (Embed : forall n prefix suffix target,
      EnumerationPath d external suffix target ->
      forall result,
      In result (enumerateAt d clocks external n (prefix ++ suffix) target) ->
      In result (enumerateAt d clocks external (n + length suffix) prefix
        (rootInstance d))).
    { intros n prefix suffix target Q. revert n prefix.
      induction Q as [|ps o en ch Q IQ EN MC MX]; intros n prefix result M.
      - cbn in *. rewrite Nat.add_0_r. rewrite app_nil_r in M. exact M.
      - rewrite length_app in *. cbn in *.
        replace (n + (length ps + 1)) with (Datatypes.S n + length ps) by lia.
        apply IQ. cbn [enumerateAt]. rewrite EN.
        apply in_app_iff. right. apply in_flat_map. exists ch.
        split; [exact MC|]. rewrite MX. apply in_app_iff. right.
        rewrite <- app_assoc. exact M. }
    assert (N : length (path ++ [child]) < fuel) by exact L.
    set (rest := fuel - length (path ++ [child])).
    assert (R : 0 < rest) by (unfold rest; lia).
    replace fuel with (rest + length (path ++ [child])) by (unfold rest; lia).
    eapply (Embed rest [] (path ++ [child]) child).
    + eapply EnumerationChild; eauto.
    + cbn. destruct rest as [|n]; [lia|].
      eapply enumeratedBody_complete; eauto.
Qed.

Definition enumerationOpaque (external : InstanceId -> bool) i : option (HMap -> bool) :=
  if external i then Some (fun _ => true) else None.

Lemma eligible_same_cut d fuel a b :
  (forall i, a i = None <-> b i = None) -> forall i,
  routeAEligibleb d a fuel i = routeAEligibleb d b fuel i.
Proof.
  intro Cut. induction fuel as [|n IH]; intro i;
    specialize (Cut i); cbn [routeAEligibleb routeAEligiblebWith]; destruct (a i), (b i);
    try reflexivity; try solve [exfalso; intuition discriminate].
  destruct (entry d i) as [e|]; [|reflexivity]. f_equal.
  induction (selected_children e); cbn [forallb]; [reflexivity|].
  now rewrite IH,IHl.
Qed.

Lemma enumerationPath_unmasked d external path owner :
  external (rootInstance d) = false ->
  EnumerationPath d external path owner -> external owner = false.
Proof. intros R P. destruct P; assumption. Qed.

Lemma routeA_enumeration_budget d external path owner :
  external (rootInstance d) = false ->
  EnumerationPath d external path owner ->
  forall fuel, routeAEligibleb d (enumerationOpaque external) fuel
    (rootInstance d) = true ->
  length path < fuel /\
  routeAEligibleb d (enumerationOpaque external) (fuel - length path) owner = true.
Proof.
  intros Root P. induction P as [|path owner e child P IH E C X]; intros fuel R.
  - assert (N : 0 < fuel).
     { destruct fuel; [|lia]. unfold routeAEligibleb, routeAEligiblebWith, enumerationOpaque in R.
      rewrite Root in R. discriminate. }
    cbn. rewrite Nat.sub_0_r. auto.
  - destruct (IH fuel R) as [L Q].
    pose proof (enumerationPath_unmasked _ _ _ _ Root P) as O.
    destruct (fuel - length path) as [|n] eqn:N; [lia|].
    change (match enumerationOpaque external owner with
      | Some _ => true | None => match entry d owner with
      | Some en => routeALocalb d owner && forallb
        (routeAEligibleb d (enumerationOpaque external) n) (selected_children en)
      | None => false end end = true) in Q.
    unfold enumerationOpaque at 1 in Q. rewrite O,E in Q.
    apply andb_true_iff in Q. destruct Q as [_ Q].
    rewrite forallb_forall in Q. specialize (Q child C).
    assert (Positive : 0 < n).
    { destruct n; [|lia]. unfold routeAEligibleb, routeAEligiblebWith, enumerationOpaque in Q.
      rewrite X in Q. discriminate. }
    rewrite length_app. cbn. split; [lia|].
    replace (fuel - (length path + 1)) with n by lia. exact Q.
Qed.

Theorem enumerateDrivers_complete d clocks external path owner e body :
  external (rootInstance d) = false ->
  routeAEligibleb d (enumerationOpaque external) (length (instance_table d))
    (rootInstance d) = true ->
  EnumerationPath d external path owner -> entry d owner = Some e ->
  EnumeratedBody d clocks external owner e body ->
  In {| driver_path := path; driver_body := body |}
    (enumerateDrivers d clocks external).
Proof.
  intros Root R P E B. unfold enumerateDrivers.
  eapply enumerateAt_path_complete; eauto.
  exact (proj1 (routeA_enumeration_budget _ _ _ _ Root P _ R)).
Qed.

Corollary enumerateDrivers_complete_iff d clocks external driver :
  external (rootInstance d) = false ->
  routeAEligibleb d (enumerationOpaque external) (length (instance_table d))
    (rootInstance d) = true ->
  (In driver (enumerateDrivers d clocks external) <->
   exists owner e, EnumerationPath d external (driver_path driver) owner /\
     entry d owner = Some e /\
     EnumeratedBody d clocks external owner e (driver_body driver)).
Proof.
  intros Root R. split.
  - intro M. eapply enumerateAt_origin; [constructor|exact M].
  - intros [owner [e [P [E B]]]]. destruct driver as [path body]. cbn in *.
    eapply enumerateDrivers_complete; eauto.
Qed.

Corollary enumerateDrivers_external_complete d clocks external path owner e child :
  external (rootInstance d) = false ->
  routeAEligibleb d (enumerationOpaque external) (length (instance_table d))
    (rootInstance d) = true ->
  EnumerationPath d external path owner -> entry d owner = Some e ->
  In child (selected_children e) -> external child = true ->
  In {| driver_path := path; driver_body := ExternalDriver owner child |}
    (enumerateDrivers d clocks external).
Proof.
  intros. eapply enumerateDrivers_complete; eauto. now constructor.
Qed.

Theorem initial_enumeration_exact d clocks checks boxes inputs flops tree driver :
  (forall i, checks i = None <-> boxes i = None) ->
  initialCycle d clocks checks inputs flops = Done tree ->
  (In driver (enumerateDrivers d clocks (selectedExternal boxes)) <->
   exists owner e, EnumerationPath d (selectedExternal boxes) (driver_path driver) owner /\
     entry d owner = Some e /\
     EnumeratedBody d clocks (selectedExternal boxes) owner e (driver_body driver)).
Proof.
  intros Cut Start. apply enumerateDrivers_complete_iff.
  - apply initialCycle_checks in Start as [R _]. apply Cut in R.
    unfold selectedExternal. now rewrite R.
  - rewrite (eligible_same_cut d _ _ checks).
    + unfold initialCycle in Start; cbn zeta in Start; fold (routeAEligibleb d checks) in Start. destruct (routeAEligibleb _ _ _ _); [reflexivity|discriminate].
    + intro i. rewrite Cut. unfold enumerationOpaque, selectedExternal.
      destruct (boxes i); split; congruence.
Qed.

Theorem static_child_not_root d (valid : StaticValid d) child sub parent :
  entry d child = Some sub -> instance_parent sub = Some parent ->
  child <> rootInstance d.
Proof.
  intros E P Equal. subst child.
  assert (H : Forall (fun i => HasRow (instance_table d) i
    (fun e => instance_parent e = None)) (roots d)).
  { pose proof (origin_wf d valid) as W. unfold WF, WFHierarchy in W. tauto. }
  assert (M : In (rootInstance d) (roots d)) by now left.
  destruct (proj1 (Forall_forall _ _) H _ M) as [root [R N]].
  apply (lookup_spec instance_id_eq_dec _ _ _ (origin_instance_unique d valid)) in R.
  unfold entry in E. assert (root = sub) by congruence. subst root. congruence.
Qed.
