From Stdlib Require Import List Bool FMapPositive Lia NArith ZArith SetoidList Sorting.Permutation.
Require Export Cyclith.Runtime.Comb.Capacity.
Require Export Cyclith.Runtime.Comb.Frame.
Require Export Cyclith.Runtime.Trace.Footprints.
Require Export Cyclith.Runtime.Edge.EdgePhase.
Require Import Cyclith.Runtime.Trace.DriverRegions.
Require Import Cyclith.Check.Access.
From Cyclith.Activation.Exec Require Import Prepare Invoke.
From Cyclith.Activation.Masked Require Import Storage LaneLaws StorageLaws Statement.
From Cyclith.Activation.Proofs Require Import Operands StorageLaws RegionLaws.
Import ListNotations.

(* ---- 1. Completeness of informationCheckAt ---- *)

Lemma treeDepth_child_lt (t : HMap) (k : positive) (sub : HMap) :
  match t with Node _ cs => PositiveMap.find k cs = Some sub end ->
  treeDepth sub < treeDepth t.
Proof.
  destruct t as [vs cs]. cbn [treeDepth]. intro H.
  assert (Go : forall (m : PositiveMap.tree HMap) j,
    PositiveMap.find j m = Some sub ->
    treeDepth sub <= (fix depth (t : PositiveMap.tree HMap) : nat :=
      match t with
      | PositiveMap.Leaf _ => 0
      | PositiveMap.Node l v r => Nat.max (depth l)
          (Nat.max (match v with Some s => treeDepth s | None => 0 end) (depth r))
      end) m).
  { induction m as [|l IHl v r IHr]; intros j F; cbn in F |- *.
    - destruct j; discriminate.
    - destruct j as [p|p|].
      + specialize (IHr p F). lia.
      + specialize (IHl p F). lia.
      + destruct v; [injection F as <-; lia|discriminate]. }
  specialize (Go cs k H). lia.
Qed.

Lemma laneAgrees_complete a b path key bit :
  SnapshotRefines a b -> laneAgrees a b path key bit = true.
Proof.
  intro R. unfold laneAgrees.
  destruct (laneObservation a path key bit) as [v|] eqn:O; [|reflexivity].
  rewrite (R path key bit v O). apply Bool.eqb_reflx.
Qed.

Theorem informationCheckAt_complete fuel prefix a b :
  SnapshotRefines a b ->
  match descend prefix (treeData a) with
  | None => 1 <= fuel
  | Some t => treeDepth t <= fuel
  end ->
  informationCheckAt fuel prefix a b = true.
Proof.
  revert prefix. induction fuel as [|fuel IH]; intros prefix R B.
  - cbn [informationCheckAt].
    destruct (descend prefix (treeData a)) as [t|].
    + destruct t; cbn [treeDepth] in B. lia.
    + lia.
  - cbn [informationCheckAt].
    destruct (subtreeSame a b prefix) eqn:S; [reflexivity|].
    destruct (descend prefix (treeData a)) as [[vs cs]|] eqn:D; [|reflexivity].
    apply andb_true_iff. split.
    + apply forallb_forall. intros [k v] _.
      apply forallb_forall. intros bit _.
      exact (laneAgrees_complete a b prefix k (N.of_nat bit) R).
    + apply forallb_forall. intros [k sub] InCs.
      cbn [fst snd].
      apply PositiveMap.elements_complete in InCs.
      apply IH; [exact R|].
      rewrite descend_append, D. cbn [descend HMap.child].
      rewrite instanceKey_inverse, InCs.
      pose proof (treeDepth_child_lt (Node vs cs) k sub InCs). lia.
Qed.

Corollary informationCheck_complete a b :
  SnapshotRefines a b ->
  informationCheckAt (treeDepth (treeData a)) [] a b = true.
Proof.
  intro R.
  destruct (treeDepth (treeData a)) as [|n] eqn:E.
  - destruct (treeData a); cbn in E; discriminate.
  - apply informationCheckAt_complete; [exact R|]. cbn [descend]. lia.
Qed.

(* ---- 2. Monotonicity & strict growth of knownCount ---- *)

Definition SameKeyWidths (a b : PartialHMap) : Prop :=
  forall path na nb k,
    descend path (treeData a) = Some na ->
    descend path (treeData b) = Some nb ->
    (forall v, PositiveMap.find k (variables na) = Some v ->
      exists w, PositiveMap.find k (variables nb) = Some w /\ linearWidth v = linearWidth w) /\
    (forall w, PositiveMap.find k (variables nb) = Some w ->
      exists v, PositiveMap.find k (variables na) = Some v /\ linearWidth v = linearWidth w).

Lemma fold_add_sum_le {A B} (f : A -> nat) (g : B -> nat) (xs : list A) (ys : list B) (keyA : A -> positive) (keyB : B -> positive) :
  NoDup (map keyA xs) ->
  (forall x, In x xs -> exists y, In y ys /\ keyB y = keyA x /\ f x <= g y) ->
  NoDup (map keyB ys) ->
  fold_right Nat.add 0 (map f xs) <= fold_right Nat.add 0 (map g ys).
Proof.
  revert ys. induction xs as [|x xs IH]; intros ys NDa H NDb; cbn [map fold_right]; [lia|].
  inversion NDa as [|? ? Fresh NDxs]; subst.
  destruct (H x (or_introl eq_refl)) as [y [Iy [Ek Lxy]]].
  apply in_split in Iy as [l1 [l2 ->]].
  assert (SumSplit : fold_right Nat.add 0 (map g (l1 ++ y :: l2)) =
    g y + fold_right Nat.add 0 (map g (l1 ++ l2))).
  { clear. induction l1; cbn; lia. }
  rewrite SumSplit.
  assert (NDrest : NoDup (map keyB (l1 ++ l2))).
  { rewrite map_app in NDb |- *. cbn in NDb.
    apply NoDup_remove_1 in NDb. exact NDb. }
  assert (Hrest : forall x0, In x0 xs ->
    exists y0, In y0 (l1 ++ l2) /\ keyB y0 = keyA x0 /\ f x0 <= g y0).
  { intros x0 Ix0. destruct (H x0 (or_intror Ix0)) as [y0 [Iy0 [Ek0 L0]]].
    apply in_app_or in Iy0 as [I1|[<-|I2]].
    - exists y0. split; [apply in_or_app; now left|auto].
    - exfalso. apply Fresh. replace (keyA x) with (keyA x0) by congruence. now apply in_map.
    - exists y0. split; [apply in_or_app; now right|auto]. }
  specialize (IH (l1 ++ l2) NDxs Hrest NDrest). lia.
Qed.

Lemma fold_add_sum_lt {A B} (f : A -> nat) (g : B -> nat) (xs : list A) (ys : list B) (keyA : A -> positive) (keyB : B -> positive) :
  NoDup (map keyA xs) ->
  (forall x, In x xs -> exists y, In y ys /\ keyB y = keyA x /\ f x <= g y) ->
  (exists x y, In x xs /\ In y ys /\ keyB y = keyA x /\ f x < g y) ->
  NoDup (map keyB ys) ->
  fold_right Nat.add 0 (map f xs) < fold_right Nat.add 0 (map g ys).
Proof.
  revert ys. induction xs as [|x xs IH]; intros ys NDa H [x0 [y0 [Ix0 [Iy0 [Ek0 Llt0]]]]] NDb;
    [contradiction|].
  inversion NDa as [|? ? Fresh NDxs]; subst.
  cbn [map fold_right].
  destruct (H x (or_introl eq_refl)) as [y [Iy [Ek Lxy]]].
  apply in_split in Iy as [l1 [l2 ->]].
  assert (SumSplit : fold_right Nat.add 0 (map g (l1 ++ y :: l2)) =
    g y + fold_right Nat.add 0 (map g (l1 ++ l2))).
  { clear. induction l1; cbn; lia. }
  rewrite SumSplit.
  assert (NDrest : NoDup (map keyB (l1 ++ l2))).
  { rewrite map_app in NDb |- *. cbn in NDb.
    exact (NoDup_remove_1 _ _ _ NDb). }
  assert (Hrest : forall a, In a xs ->
    exists b, In b (l1 ++ l2) /\ keyB b = keyA a /\ f a <= g b).
  { intros a Ia. destruct (H a (or_intror Ia)) as [b [Ib [Ekb Lab]]].
    apply in_app_or in Ib as [I1|[<-|I2]].
    - exists b. split; [apply in_or_app; now left|auto].
    - exfalso. apply Fresh. replace (keyA x) with (keyA a) by congruence. now apply in_map.
    - exists b. split; [apply in_or_app; now right|auto]. }
  destruct Ix0 as [<-|Ix0].
  - destruct (in_app_or l1 (y :: l2) y0 Iy0) as [I1|[<-|I2]].
    + exfalso. rewrite map_app in NDb. cbn in NDb.
      apply NoDup_remove_2 in NDb. apply NDb. rewrite Ek.
      replace (keyA x) with (keyB y0) by congruence.
      apply in_app_iff. left. now apply in_map.
    + pose proof (fold_add_sum_le f g xs (l1 ++ l2) keyA keyB NDxs Hrest NDrest). lia.
    + exfalso. rewrite map_app in NDb. cbn in NDb.
      apply NoDup_remove_2 in NDb. apply NDb.
      replace (keyB y) with (keyB y0) by congruence.
      apply in_app_iff. right. now apply in_map.
  - (* x0 in xs *)
    assert (Ex : exists a b, In a xs /\ In b (l1 ++ l2) /\ keyB b = keyA a /\ f a < g b).
    { exists x0, y0.
      destruct (in_app_or l1 (y :: l2) y0 Iy0) as [I1|[<-|I2]].
      - split; [exact Ix0|split; [apply in_or_app; now left|auto]].
      - exfalso. apply Fresh. rewrite <- Ek. replace (keyB y) with (keyA x0) by congruence. now apply in_map.
      - split; [exact Ix0|split; [apply in_or_app; now right|auto]]. }
    pose proof (IH (l1 ++ l2) NDxs Hrest Ex NDrest). lia.
Qed.

Lemma filter_length_le_of_impl {A} (p q : A -> bool) xs :
  (forall x, In x xs -> p x = true -> q x = true) ->
  List.length (filter p xs) <= List.length (filter q xs).
Proof.
  induction xs as [|x xs IH]; intro H; cbn; [lia|].
  specialize (IH (fun y Hy => H y (or_intror Hy))).
  destruct (p x) eqn:Px.
  - rewrite (H x (or_introl eq_refl) Px). cbn. lia.
  - destruct (q x); cbn; lia.
Qed.

Lemma filter_length_lt_of_impl {A} (p q : A -> bool) xs :
  (forall x, In x xs -> p x = true -> q x = true) ->
  (exists x, In x xs /\ p x = false /\ q x = true) ->
  List.length (filter p xs) < List.length (filter q xs).
Proof.
  induction xs as [|x xs IH]; intros H [y [Iy [Py Qy]]]; [contradiction|].
  cbn. destruct Iy as [<-|Iy].
  - rewrite Py, Qy. cbn.
    pose proof (filter_length_le_of_impl p q xs (fun z Hz => H z (or_intror Hz))). lia.
  - specialize (IH (fun z Hz => H z (or_intror Hz)) (ex_intro _ y (conj Iy (conj Py Qy)))).
    destruct (p x) eqn:Px.
    + rewrite (H x (or_introl eq_refl) Px). cbn. lia.
    + destruct (q x); cbn; lia.
Qed.

Lemma elements_keys_NoDup {A} (m : PositiveMap.t A) :
  NoDup (map fst (PositiveMap.elements m)).
Proof.
  pose proof (PositiveMap.elements_3w m) as ND.
  induction ND as [|[k v] l Fresh _ IH]; cbn; [constructor|].
  constructor; [|exact IH]. intro Hin. apply in_map_iff in Hin as [[k' v'] [Ek In]].
  cbn in Ek. subst k'. apply Fresh.
  apply InA_alt. exists (k, v'). split; [reflexivity|exact In].
Qed.

Lemma knownCountAt_refines_le fuelA fuelB path a b :
  sameSkeleton (treeData a) (treeData b) ->
  SameKeyWidths a b ->
  SnapshotRefines a b ->
  (match descend path (treeData a) with None => True | Some t => treeDepth t <= fuelA end) ->
  (match descend path (treeData b) with None => True | Some t => treeDepth t <= fuelB end) ->
  knownCountAt fuelA path a <= knownCountAt fuelB path b.
Proof.
  revert fuelB path. induction fuelA as [|fa IH]; intros fuelB path Sk W R Ba Bb.
  - cbn [knownCountAt]. lia.
  - destruct fuelB as [|fb].
    + destruct (descend path (treeData a)) as [ta|] eqn:Da.
      * pose proof (proj1 (Sk path) (ex_intro _ ta Da)) as [tb Db].
        rewrite Db in Bb. destruct tb; cbn [treeDepth] in Bb. lia.
      * cbn [knownCountAt]. rewrite Da. lia.
    + cbn [knownCountAt].
      destruct (descend path (treeData a)) as [[va ca]|] eqn:Da.
      2: { lia. }
      pose proof (proj1 (Sk path) (ex_intro _ _ Da)) as [[vb cb] Db].
      rewrite Db in Bb. rewrite Db. apply Nat.add_le_mono.
      * apply (fold_add_sum_le _ _ _ _ fst fst (elements_keys_NoDup va)); [|exact (elements_keys_NoDup vb)].
        intros [k v] InVa. apply PositiveMap.elements_complete in InVa.
        destruct (proj1 (W path (Node va ca) (Node vb cb) k Da Db) v InVa) as [w [InVb Wvw]].
        exists (k, w). split; [now apply PositiveMap.elements_correct|]. split; [reflexivity|].
        cbn [fst snd]. rewrite Wvw. apply filter_length_le_of_impl.
        intros bit _ Ha.
        destruct (laneObservation a path k (N.of_nat bit)) as [val|] eqn:Oa; [|discriminate].
        rewrite (R path k (N.of_nat bit) val Oa). reflexivity.
      * apply (fold_add_sum_le _ _ _ _ fst fst (elements_keys_NoDup ca)); [|exact (elements_keys_NoDup cb)].
        intros [k subA] InCa. apply PositiveMap.elements_complete in InCa.
        assert (DsubA : descend (path ++ [instanceOfKey k]) (treeData a) = Some subA).
        { rewrite descend_append, Da. cbn [descend HMap.child].
          now rewrite instanceKey_inverse, InCa. }
        destruct (proj1 (Sk (path ++ [instanceOfKey k])) (ex_intro _ _ DsubA)) as [subB DsubB].
        rewrite descend_append, Db in DsubB. cbn [descend HMap.child] in DsubB.
        rewrite instanceKey_inverse in DsubB.
        destruct (PositiveMap.find k cb) as [sB|] eqn:InCb; [|discriminate].
        injection DsubB as <-.
        exists (k, sB). split; [now apply PositiveMap.elements_correct|]. split; [reflexivity|].
        cbn [fst snd]. apply IH; auto.
        -- rewrite DsubA. pose proof (treeDepth_child_lt (Node va ca) k subA InCa). lia.
        -- rewrite descend_append, Db. cbn [descend HMap.child].
           rewrite instanceKey_inverse, InCb.
           pose proof (treeDepth_child_lt (Node vb cb) k sB InCb). lia.
Qed.

Theorem knownCount_refines_le a b :
  sameSkeleton (treeData a) (treeData b) ->
  SameKeyWidths a b ->
  SnapshotRefines a b ->
  knownCount a <= knownCount b.
Proof.
  intros Sk W R. unfold knownCount.
  apply knownCountAt_refines_le; auto; cbn [descend]; lia.
Qed.

Theorem knownCount_refines_eq a b :
  sameSkeleton (treeData a) (treeData b) ->
  SameKeyWidths a b ->
  SnapshotRefines a b ->
  SnapshotRefines b a ->
  knownCount a = knownCount b.
Proof.
  intros Sk W Rab Rba.
  apply Nat.le_antisymm.
  - exact (knownCount_refines_le a b Sk W Rab).
  - apply knownCount_refines_le; auto.
    + intro p. symmetry. exact (Sk p).
    + intros p na nb k Da Db. pose proof (W p nb na k Db Da) as [H1 H2].
      split; [intros v Hv; destruct (H2 v Hv) as [w [Hw E]]; eauto
             |intros w Hw; destruct (H1 w Hw) as [v [Hv E]]; eauto].
Qed.

Lemma knownCountAt_strict_of_new_lane fuelA fuelB prefix a b :
  sameSkeleton (treeData a) (treeData b) ->
  SameKeyWidths a b ->
  SnapshotRefines a b ->
  (match descend prefix (treeData a) with None => True | Some t => treeDepth t <= fuelA end) ->
  (match descend prefix (treeData b) with None => True | Some t => treeDepth t <= fuelB end) ->
  (exists suffix k bit v,
    laneObservation a (prefix ++ suffix) k bit = None /\
    laneObservation b (prefix ++ suffix) k bit = Some v) ->
  knownCountAt fuelA prefix a < knownCountAt fuelB prefix b.
Proof.
  revert fuelB prefix. induction fuelA as [|fa IH]; intros fuelB prefix Sk W R Ba Bb [suffix [k [bit [val [Oa Ob]]]]].
  - destruct (descend prefix (treeData a)) as [ta|] eqn:Da.
    + destruct ta; cbn [treeDepth] in Ba. lia.
    + destruct (descend prefix (treeData b)) as [tb|] eqn:Db.
      * pose proof (proj2 (Sk prefix) (ex_intro _ tb Db)) as [ta Da']. congruence.
      * apply laneObservation_present in Ob as [nb [_ [Ob _]]].
        rewrite descend_append, Db in Ob. discriminate.
  - destruct (descend prefix (treeData a)) as [[va ca]|] eqn:Da.
    2: { destruct (descend prefix (treeData b)) as [tb|] eqn:Db.
         - pose proof (proj2 (Sk prefix) (ex_intro _ tb Db)) as [ta Da']. congruence.
         - apply laneObservation_present in Ob as [nb [_ [Ob _]]].
           rewrite descend_append, Db in Ob. discriminate. }
    pose proof (proj1 (Sk prefix) (ex_intro _ _ Da)) as [[vb cb] Db].
    destruct fuelB as [|fb].
    { rewrite Db in Bb. cbn [treeDepth] in Bb. lia. }
    rewrite Db in Bb. cbn [knownCountAt]. rewrite Da, Db.
    destruct suffix as [|child rest].
    + rewrite app_nil_r in Oa, Ob.
      pose proof (laneObservation_present _ _ _ _ _ Ob) as [nb [wb [Db' [Fw Bbit]]]].
      rewrite Db in Db'. injection Db' as <-.
      destruct (proj2 (W prefix (Node va ca) (Node vb cb) k Da Db) wb Fw) as [va_v [Fv Wvw]].
      assert (LtLeft :
        fold_right Nat.add 0 (map (fun kv => List.length (filter (fun b0 =>
          match laneObservation a prefix (fst kv) (N.of_nat b0) with Some _ => true | None => false end)
          (seq 0 (N.to_nat (linearWidth (snd kv)))))) (PositiveMap.elements va)) <
        fold_right Nat.add 0 (map (fun kv => List.length (filter (fun b0 =>
          match laneObservation b prefix (fst kv) (N.of_nat b0) with Some _ => true | None => false end)
          (seq 0 (N.to_nat (linearWidth (snd kv)))))) (PositiveMap.elements vb))).
      { apply (fold_add_sum_lt _ _ _ _ fst fst (elements_keys_NoDup va)); [| |exact (elements_keys_NoDup vb)].
        - intros [k0 v0] InVa. apply PositiveMap.elements_complete in InVa.
          destruct (proj1 (W prefix (Node va ca) (Node vb cb) k0 Da Db) v0 InVa) as [w0 [InVb W0]].
          exists (k0, w0). split; [now apply PositiveMap.elements_correct|]. split; [reflexivity|].
          cbn [fst snd]. rewrite W0. apply filter_length_le_of_impl.
          intros b0 _ Ha. destruct (laneObservation a prefix k0 (N.of_nat b0)) as [x|] eqn:Ox; [|discriminate].
          rewrite (R prefix k0 (N.of_nat b0) x Ox). reflexivity.
        - exists (k, va_v), (k, wb).
          split; [now apply PositiveMap.elements_correct|].
          split; [now apply PositiveMap.elements_correct|].
          split; [reflexivity|]. cbn [fst snd]. rewrite Wvw.
          apply filter_length_lt_of_impl.
          + intros b0 _ Ha. destruct (laneObservation a prefix k (N.of_nat b0)) as [x|] eqn:Ox; [|discriminate].
            rewrite (R prefix k (N.of_nat b0) x Ox). reflexivity.
          + exists (N.to_nat bit). split.
            * apply in_seq. split; [lia|]. lia.
            * rewrite N2Nat.id, Oa, Ob. auto. }
      assert (LeRight :
        fold_right Nat.add 0 (map (fun kv => knownCountAt fa (prefix ++ [instanceOfKey (fst kv)]) a) (PositiveMap.elements ca)) <=
        fold_right Nat.add 0 (map (fun kv => knownCountAt fb (prefix ++ [instanceOfKey (fst kv)]) b) (PositiveMap.elements cb))).
      { apply (fold_add_sum_le _ _ _ _ fst fst (elements_keys_NoDup ca)); [|exact (elements_keys_NoDup cb)].
        intros [kc subA] InCa. apply PositiveMap.elements_complete in InCa.
        assert (DsubA : descend (prefix ++ [instanceOfKey kc]) (treeData a) = Some subA).
        { rewrite descend_append, Da. cbn [descend HMap.child]. now rewrite instanceKey_inverse, InCa. }
        destruct (proj1 (Sk (prefix ++ [instanceOfKey kc])) (ex_intro _ _ DsubA)) as [subB DsubB].
        rewrite descend_append, Db in DsubB. cbn [descend HMap.child] in DsubB.
        rewrite instanceKey_inverse in DsubB.
        destruct (PositiveMap.find kc cb) as [sB|] eqn:InCb; [|discriminate].
        injection DsubB as <-. exists (kc, sB). split; [now apply PositiveMap.elements_correct|].
        split; [reflexivity|]. cbn [fst snd]. apply knownCountAt_refines_le; auto.
        - rewrite DsubA. pose proof (treeDepth_child_lt (Node va ca) kc subA InCa). lia.
        - rewrite descend_append, Db. cbn [descend HMap.child].
          rewrite instanceKey_inverse, InCb.
          pose proof (treeDepth_child_lt (Node vb cb) kc sB InCb). lia. }
      lia.
    + pose proof (laneObservation_present _ _ _ _ _ Ob) as [nb [_ [Db' _]]].
      rewrite descend_append, Db in Db'. cbn [descend HMap.child] in Db'.
      destruct (PositiveMap.find (instanceKey child) cb) as [subB|] eqn:InCb; [|discriminate].
      assert (DsubB : descend (prefix ++ [child]) (treeData b) = Some subB).
      { rewrite descend_append, Db. cbn [descend HMap.child]. now rewrite InCb. }
      destruct (proj2 (Sk (prefix ++ [child])) (ex_intro _ _ DsubB)) as [subA DsubA].
      rewrite descend_append, Da in DsubA. cbn [descend HMap.child] in DsubA.
      destruct (PositiveMap.find (instanceKey child) ca) as [sA|] eqn:InCa; [|discriminate].
      injection DsubA as <-.
      assert (InstInv : instanceOfKey (instanceKey child) = child).
      { destruct child as [n]. unfold instanceOfKey, instanceKey. now rewrite N.pos_pred_succ. }
      assert (LeLeft :
        fold_right Nat.add 0 (map (fun kv => List.length (filter (fun b0 =>
          match laneObservation a prefix (fst kv) (N.of_nat b0) with Some _ => true | None => false end)
          (seq 0 (N.to_nat (linearWidth (snd kv)))))) (PositiveMap.elements va)) <=
        fold_right Nat.add 0 (map (fun kv => List.length (filter (fun b0 =>
          match laneObservation b prefix (fst kv) (N.of_nat b0) with Some _ => true | None => false end)
          (seq 0 (N.to_nat (linearWidth (snd kv)))))) (PositiveMap.elements vb))).
      { apply (fold_add_sum_le _ _ _ _ fst fst (elements_keys_NoDup va)); [|exact (elements_keys_NoDup vb)].
        intros [k0 v0] InVa. apply PositiveMap.elements_complete in InVa.
        destruct (proj1 (W prefix (Node va ca) (Node vb cb) k0 Da Db) v0 InVa) as [w0 [InVb W0]].
        exists (k0, w0). split; [now apply PositiveMap.elements_correct|]. split; [reflexivity|].
        cbn [fst snd]. rewrite W0. apply filter_length_le_of_impl.
        intros b0 _ Ha. destruct (laneObservation a prefix k0 (N.of_nat b0)) as [x|] eqn:Ox; [|discriminate].
        rewrite (R prefix k0 (N.of_nat b0) x Ox). reflexivity. }
      assert (LtRight :
        fold_right Nat.add 0 (map (fun kv => knownCountAt fa (prefix ++ [instanceOfKey (fst kv)]) a) (PositiveMap.elements ca)) <
        fold_right Nat.add 0 (map (fun kv => knownCountAt fb (prefix ++ [instanceOfKey (fst kv)]) b) (PositiveMap.elements cb))).
      { apply (fold_add_sum_lt _ _ _ _ fst fst (elements_keys_NoDup ca)); [| |exact (elements_keys_NoDup cb)].
        - intros [kc sA0] InCa0. apply PositiveMap.elements_complete in InCa0.
          assert (DsA0 : descend (prefix ++ [instanceOfKey kc]) (treeData a) = Some sA0).
          { rewrite descend_append, Da. cbn [descend HMap.child]. now rewrite instanceKey_inverse, InCa0. }
          destruct (proj1 (Sk (prefix ++ [instanceOfKey kc])) (ex_intro _ _ DsA0)) as [sB0 DsB0].
          rewrite descend_append, Db in DsB0. cbn [descend HMap.child] in DsB0.
          rewrite instanceKey_inverse in DsB0.
          destruct (PositiveMap.find kc cb) as [sB1|] eqn:InCb0; [|discriminate].
          injection DsB0 as <-. exists (kc, sB1). split; [now apply PositiveMap.elements_correct|].
          split; [reflexivity|]. cbn [fst snd]. apply knownCountAt_refines_le; auto.
          + rewrite DsA0. pose proof (treeDepth_child_lt (Node va ca) kc sA0 InCa0). lia.
          + rewrite descend_append, Db. cbn [descend HMap.child].
            rewrite instanceKey_inverse, InCb0.
            pose proof (treeDepth_child_lt (Node vb cb) kc sB1 InCb0). lia.
        - exists (instanceKey child, sA), (instanceKey child, subB).
          split; [now apply PositiveMap.elements_correct|].
          split; [now apply PositiveMap.elements_correct|].
          split; [reflexivity|]. cbn [fst snd]. rewrite InstInv.
          apply IH; auto.
          + rewrite descend_append, Da. cbn [descend HMap.child]. rewrite InCa.
            pose proof (treeDepth_child_lt (Node va ca) (instanceKey child) sA InCa). lia.
          + rewrite DsubB.
            pose proof (treeDepth_child_lt (Node vb cb) (instanceKey child) subB InCb). lia.
          + exists rest, k, bit, val. rewrite <- app_assoc. cbn [app]. auto. }
      lia.
Qed.

Theorem knownCount_strict_of_new_lane a b :
  sameSkeleton (treeData a) (treeData b) ->
  SameKeyWidths a b ->
  SnapshotRefines a b ->
  (exists path k bit v,
    laneObservation a path k bit = None /\
    laneObservation b path k bit = Some v) ->
  knownCount a < knownCount b.
Proof.
  intros Sk W R [path [k [bit [v [Oa Ob]]]]]. unfold knownCount.
  apply knownCountAt_strict_of_new_lane; auto; cbn [descend]; try lia.
  exists path, k, bit, v. auto.
Qed.

(* ---- 3. Capacity bound: informationRankN <= settlingCapacityN ---- *)

Lemma linearWidth_conforms l v : conforms l v = true -> linearWidth v = sizeOf l.
Proof.
  revert v. induction l as [p|r el IH]; intros [x|xs] C; cbn in C; try discriminate.
  - apply Pos.eqb_eq in C. cbn [linearWidth sizeOf width]. now rewrite C.
  - apply andb_true_iff in C as [Len All]. apply N.eqb_eq in Len.
    cbn [linearWidth sizeOf].
    assert (Sum : forall ys, forallb (conforms el) ys = true ->
      fold_right (fun x n => (linearWidth x + n)%N) 0%N ys = (N.of_nat (List.length ys) * sizeOf el)%N).
    { induction ys as [|y ys T]; intro F; cbn [forallb fold_right List.length] in F |- *; [lia|].
      apply andb_true_iff in F as [Fy Ft]. rewrite (IH _ Fy), (T Ft).
      rewrite Nat2N.inj_succ, N.mul_succ_l. lia. }
    rewrite (Sum xs All), Len. reflexivity.
Qed.

Lemma laneCapacityAt_eq_initialCapacityN fuel path tree :
  (match descend path tree with None => True | Some t => treeDepth t <= fuel end) ->
  N.of_nat (laneCapacityAt fuel path (mkPartialHMap tree emptyTree)) =
  match descend path tree with None => 0%N | Some t => initialCapacityN t end.
Proof.
  revert path. induction fuel as [|fuel IH]; intros path B.
  - cbn [laneCapacityAt].
    destruct (descend path tree) as [[vs cs]|]; [cbn in B; lia|reflexivity].
  - cbn [laneCapacityAt].
    cbn [treeData]. destruct (descend path tree) as [[vs cs]|] eqn:D; [|reflexivity].
    cbn [initialCapacityN].
    rewrite Nat2N.inj_add. f_equal.
    + rewrite PositiveMap.fold_1.
      assert (FL : forall (xs : list (PositiveMap.key * Value)) acc,
        (N.of_nat (fold_right Nat.add 0%nat (map (fun kv => N.to_nat (linearWidth (snd kv))) xs)) + acc)%N =
        fold_left (fun a p => (linearWidth (snd p) + a)%N) xs acc).
      { clear. induction xs as [|[k v] rest IHr]; intro acc; cbn; [lia|].
        rewrite Nat2N.inj_add, N2Nat.id, <- IHr. lia. }
      rewrite <- (FL _ 0%N). lia.
    + (* Note: PositiveMap.elements cs matches tree fold sum *)
      assert (SumNat : forall (xs : list (positive * HMap)),
        (forall k sub, In (k, sub) xs -> PositiveMap.find k cs = Some sub) ->
        N.of_nat (fold_right Nat.add 0 (map (fun kv =>
          laneCapacityAt fuel (path ++ [instanceOfKey (fst kv)]) (mkPartialHMap tree emptyTree)) xs)) =
        fold_right (fun kv n => (initialCapacityN (snd kv) + n)%N) 0%N xs).
      { induction xs as [|[k sub] rest IHr]; intro Hm; cbn; [reflexivity|].
        rewrite Nat2N.inj_add, IHr by (intros; apply Hm; now right).
        f_equal. rewrite IH.
        - rewrite descend_append, D. cbn [descend HMap.child].
          now rewrite instanceKey_inverse, (Hm k sub (or_introl eq_refl)).
        - rewrite descend_append, D. cbn [descend HMap.child].
          rewrite instanceKey_inverse, (Hm k sub (or_introl eq_refl)).
          pose proof (treeDepth_child_lt (Node vs cs) k sub (Hm k sub (or_introl eq_refl))). lia. }
      rewrite SumNat by (intros k sub Hin; now apply PositiveMap.elements_complete).
      (* Relate PositiveMap.elements sum to tree recursion *)
      assert (TreeFold : forall (m : PositiveMap.tree HMap) acc,
        fold_right (fun kv n => (initialCapacityN (snd kv) + n)%N) acc (PositiveMap.elements m) =
        ((fix total (t : PositiveMap.tree HMap) : N :=
          match t with
          | PositiveMap.Leaf _ => 0%N
          | PositiveMap.Node l v r =>
              (total l + (match v with Some sub => initialCapacityN sub | None => 0%N end) + total r)%N
          end) m + acc)%N).
      { intro m. unfold PositiveMap.elements.
        assert (Go : forall (t : PositiveMap.tree HMap) (i : positive) acc,
          fold_right (fun kv n => (initialCapacityN (snd kv) + n)%N) acc (PositiveMap.xelements t i) =
          ((fix total (t : PositiveMap.tree HMap) : N :=
            match t with
            | PositiveMap.Leaf _ => 0%N
            | PositiveMap.Node l v r =>
                (total l + (match v with Some sub => initialCapacityN sub | None => 0%N end) + total r)%N
            end) t + acc)%N).
        { induction t as [|l IHl v r IHr]; intros i acc; cbn [PositiveMap.xelements fold_right]; [lia|].
          destruct v as [sub|]; rewrite fold_right_app; cbn [fold_right snd];
            rewrite IHl, IHr; lia. }
        intro acc. rewrite Go. cbn. lia. }
      rewrite TreeFold. lia.
Qed.

Lemma laneCapacity_eq_initialCapacityN snap :
  N.of_nat (laneCapacity snap) = initialCapacityN (treeData snap).
Proof.
  unfold laneCapacity.
  assert (Eq : forall fuel path,
    laneCapacityAt fuel path snap =
    laneCapacityAt fuel path (mkPartialHMap (treeData snap) emptyTree)).
  { induction fuel as [|f IH]; intro path; cbn [laneCapacityAt]; [reflexivity|].
    cbn [treeData]. destruct (descend path (treeData snap)) as [[vs cs]|]; [|reflexivity].
    f_equal. f_equal. apply map_ext. intros [k t]. apply IH. }
  rewrite Eq. apply laneCapacityAt_eq_initialCapacityN. cbn [descend]. lia.
Qed.

Theorem knownCount_le_initialCapacityN snap :
  (informationRankN snap <= initialCapacityN (treeData snap))%N.
Proof.
  unfold informationRankN.
  rewrite <- laneCapacity_eq_initialCapacityN.
  pose proof (knownCount_bounded snap). lia.
Qed.

Theorem knownCount_le_settlingCapacityN d start snap :
  (initialCapacityN (treeData snap) <= initialCapacityN (treeData start))%N ->
  (informationRankN snap <= settlingCapacityN d start)%N.
Proof.
  intro H. unfold settlingCapacityN.
  pose proof (knownCount_le_initialCapacityN snap). lia.
Qed.

(* ---- 4. Completeness of logCoveredCheck / activationLogsCheck ---- *)

Lemma spanLaneCheck_complete d s key bit :
  SpanLane d s key bit -> spanLaneCheck d s key bit = true.
Proof.
  intros [Slot [n [Coord [Lo Hi]]]]. unfold spanLaneCheck.
  rewrite Slot. destruct (symbol_id_eq_dec (storage s) (storage s)); [|contradiction].
  rewrite Coord. apply andb_true_iff. split; [apply Z.leb_le|apply Z.ltb_lt]; assumption.
Qed.

Lemma coveredLaneCheck_complete d spans key bit :
  (exists s, In s spans /\ SpanLane d s key bit) ->
  coveredLaneCheck d spans key bit = true.
Proof.
  intros [s [InS L]]. unfold coveredLaneCheck. apply existsb_exists.
  exists s. split; [exact InS|exact (spanLaneCheck_complete d s key bit L)].
Qed.

Lemma segmentCoveredCheck_complete d spans seg :
  (forall key bit, Covers seg key bit -> exists s, In s spans /\ SpanLane d s key bit) ->
  segmentCoveredCheck d spans seg = true.
Proof.
  intro H. unfold segmentCoveredCheck. apply forallb_forall.
  intros bit InB. apply coveredLaneCheck_complete. apply H.
  split; [reflexivity|]. unfold intervalBits in InB.
  apply in_map_iff in InB as [n [<- InS]]. apply in_seq in InS. unfold bitLimit. lia.
Qed.

Lemma writeCoveredCheck_complete d spans w :
  (forall key bit, WriteTarget w key bit -> exists s, In s spans /\ SpanLane d s key bit) ->
  (match fst w with
   | RootAt l k => forall lane, In lane (layoutLanes l) ->
       exists n, laneOffset l (fst lane) (snd lane) = Some n
   | _ => exists pieces, prepare (fst w) (snd w) = Done pieces
   end) ->
  writeCoveredCheck d spans w = true.
Proof.
  destruct w as [a v]. destruct a as [l k|l b u|l aa]; cbn [writeCoveredCheck fst snd];
    intros Cov Prep.
  - apply forallb_forall. intros [path bit] InL.
    destruct (Prep (path, bit) InL) as [n Off].
    apply coveredLaneCheck_complete. apply Cov.
    cbn [WriteTarget]. split; [reflexivity|now exists n].
  - destruct Prep as [pieces P]. rewrite P. apply forallb_forall.
    intros p InP. apply segmentCoveredCheck_complete.
    intros key bit C. apply Cov. cbn [WriteTarget]. exists pieces, p. auto.
  - destruct Prep as [pieces P]. rewrite P. apply forallb_forall.
    intros p InP. apply segmentCoveredCheck_complete.
    intros key bit C. apply Cov. cbn [WriteTarget]. exists pieces, p. auto.
Qed.

Lemma layoutLanes_sound l lane :
  In lane (layoutLanes l) -> exists n, laneOffset l (fst lane) (snd lane) = Some n.
Proof.
  revert lane. induction l as [p|r el IH]; intros lane H; cbn [layoutLanes] in H.
  - apply in_map_iff in H as [bit [<- InB]]. unfold intervalBits in InB.
    apply in_map_iff in InB as [n [<- InS]]. apply in_seq in InS.
    cbn [fst snd laneOffset].
    assert (B : (0 <=? 0 + Z.of_nat n)%Z && (0 + Z.of_nat n <? Z.pos (packed_width p))%Z = true).
    { apply andb_true_iff. split; [apply Z.leb_le|apply Z.ltb_lt]; lia. }
    rewrite B. eauto.
  - apply in_flat_map in H as [j [InS InM]].
    apply in_map_iff in InM as [[rest bit] [<- InR]].
    apply in_seq in InS. destruct (IH (rest, bit) InR) as [n Off].
    cbn [fst snd] in Off. cbn [fst snd laneOffset].
    assert (Jb : (N.of_nat j <? extent r)%N = true) by (apply N.ltb_lt; lia).
    rewrite Jb, Off. cbn [option_map]. eauto.
Qed.

Theorem logCoveredCheck_complete d spans ws :
  LogCovered d spans ws ->
  (forall a v, In (a, v) ws ->
    match a with
    | RootAt _ _ => True
    | _ => exists pieces, prepare a v = Done pieces
    end) ->
  logCoveredCheck d spans ws = true.
Proof.
  intros Cov Prep. unfold logCoveredCheck. apply forallb_forall.
  intros [a v] InW. apply writeCoveredCheck_complete.
  - intros key bit Wt. apply Cov. exists (a, v). auto.
  - destruct a as [l k|l b u|l aa]; cbn [fst snd]; [apply layoutLanes_sound|exact (Prep _ _ InW)|exact (Prep _ _ InW)].
Qed.

Theorem activationLogsCheck_complete d p bs ns :
  LogCovered d (bodyWrites d true p) bs ->
  LogCovered d (bodyWrites d false p) ns ->
  (forall a v, In (a, v) bs -> match a with RootAt _ _ => True | _ => exists ps, prepare a v = Done ps end) ->
  (forall a v, In (a, v) ns -> match a with RootAt _ _ => True | _ => exists ps, prepare a v = Done ps end) ->
  activationLogsCheck d p bs ns = true.
Proof.
  intros Cb Cn Pb Pn. unfold activationLogsCheck.
  rewrite (logCoveredCheck_complete d _ bs Cb Pb),
          (logCoveredCheck_complete d _ ns Cn Pn).
  reflexivity.
Qed.

Theorem activateFootprintChecked_of_activate d height p e after bs ns :
  Statement.activate d height p e = Done ((after, bs), ns) ->
  activationLogsCheck d p bs ns = true ->
  activateFootprintChecked d height p e = Done ((after, bs), ns).
Proof.
  intros A C. apply activateFootprintChecked_exact. auto.
Qed.

(* ---- 5. Completeness of effectsDisjoint ---- *)

Lemma laneOffset_inj l : forall p1 i1 p2 i2 n,
  laneOffset l p1 i1 = Some n -> laneOffset l p2 i2 = Some n -> p1 = p2 /\ i1 = i2.
Proof.
  induction l as [p|r el IH]; intros p1 i1 p2 i2 n H1 H2;
    destruct p1 as [|j1 t1]; destruct p2 as [|j2 t2];
    cbn [laneOffset] in H1, H2; try discriminate.
  - destruct (_ && _); [|discriminate]. destruct (_ && _); [|discriminate].
    injection H1 as <-. injection H2 as E. split; [reflexivity|exact (eq_sym E)].
  - destruct (N.of_nat j1 <? extent r)%N eqn:B1; [|discriminate].
    destruct (N.of_nat j2 <? extent r)%N eqn:B2; [|discriminate].
    destruct (laneOffset el t1 i1) as [m1|] eqn:M1; [|discriminate].
    destruct (laneOffset el t2 i2) as [m2|] eqn:M2; [|discriminate].
    injection H1 as E1. injection H2 as E2.
    pose proof (laneOffset_bounds el t1 i1 m1 M1) as R1.
    pose proof (laneOffset_bounds el t2 i2 m2 M2) as R2.
    assert (Hj : j1 = j2).
    { assert (Spos : (0 < Z.of_N (sizeOf el))%Z) by lia. nia. }
    subst j2. assert (Hm : m1 = m2) by lia. subst m2.
    destruct (IH t1 i1 t2 i2 m1 M1 M2) as [-> ->]. auto.
Qed.

Lemma laneCoordinate_inj d k1 i1 k2 i2 n :
  slot k1 = slot k2 ->
  laneCoordinate d k1 i1 = Some n ->
  laneCoordinate d k2 i2 = Some n ->
  k1 = k2 /\ i1 = i2.
Proof.
  intros EqS H1 H2. unfold laneCoordinate in H1, H2. pose proof EqS as EqS'. rewrite EqS in H1.
  destruct (slot k2) as [s|s] eqn:Sk2; [|discriminate].
  destruct (table_lookup symbol_id_eq_dec s (symbol_table d)) as [decl|]; [|discriminate].
  destruct (shapeOf d (symbol_type decl)) as [l|]; [|discriminate].
  destruct (laneOffset_inj l (positions k1) i1 (positions k2) i2 n H1 H2) as [Hp Hi].
  destruct k1, k2; cbn in EqS', Sk2, Hp; subst; auto.
Qed.

Lemma pathOffset_laneOffset l v path i off x :
  conforms l v = true ->
  pathOffset path v = Some off ->
  leafAt path v = Some x ->
  (0 <= i < Z.pos (szWidth x))%Z ->
  laneOffset l path i = Some (Z.of_N (off + Z.to_N i)).
Proof.
  revert l v off x. induction path as [|j rest IH]; intros [p|r el] [a|xs] off x C P L B;
    cbn [conforms pathOffset leafAt valueAt laneOffset] in C, P, L; try discriminate.
  - injection P as <-. injection L as <-. apply Pos.eqb_eq in C.
    cbn [laneOffset]. rewrite <- C.
    assert (Hb : (0 <=? i)%Z && (i <? Z.pos (szWidth a))%Z = true).
    { apply andb_true_iff. split; [apply Z.leb_le|apply Z.ltb_lt]; lia. }
    rewrite Hb. f_equal. lia.
  - apply andb_true_iff in C as [Len All]. apply N.eqb_eq in Len.
    destruct (nth_error xs j) as [u|] eqn:U; [|discriminate].
    destruct (pathOffset rest u) as [ou|] eqn:OU; [|discriminate].
    injection P as <-. unfold leafAt in L; cbn [valueAt] in L; rewrite U in L.
    assert (Hj : (N.of_nat j <? extent r)%N = true).
    { apply N.ltb_lt. assert (j < List.length xs) by (apply nth_error_Some; congruence). lia. }
    assert (Fu : conforms el u = true).
    { rewrite forallb_forall in All. apply All. now apply nth_error_In in U. }
    assert (Pref : forall ys k, k <= List.length ys -> forallb (conforms el) ys = true ->
      fold_right (fun w n => (valueWidth w + n)%N) 0%N (firstn k ys) =
      (N.of_nat k * sizeOf el)%N).
    { induction ys as [|y ys T]; intros [|k] Lk Fy; cbn [firstn fold_right List.length forallb] in Lk, Fy |- *; try lia.
      apply andb_true_iff in Fy as [Hy Ht].
      rewrite (T k ltac:(lia) Ht).
      change (valueWidth y) with (linearWidth y).
      rewrite (linearWidth_conforms el y Hy). rewrite Nat2N.inj_succ, N.mul_succ_l. lia. }
    assert (Jle : j <= List.length xs).
    { assert (j < List.length xs) by (apply nth_error_Some; congruence). lia. }
    cbn [laneOffset]. rewrite Hj, (IH el u ou x Fu OU L B). cbn.
    rewrite (Pref xs j Jle All), !N2Z.inj_add, ?N2Z.inj_mul, <- ?nat_N_Z.
    f_equal. lia.
Qed.

Lemma laneOffset_pathOffset l v path i n :
  conforms l v = true ->
  laneOffset l path i = Some n ->
  exists off x,
    pathOffset path v = Some off /\
    leafAt path v = Some x /\
    (0 <= i < Z.pos (szWidth x))%Z /\
    n = Z.of_N (off + Z.to_N i).
Proof.
  revert l v n. induction path as [|j rest IH]; intros [p|r el] [a|xs] n C H;
    cbn [conforms laneOffset] in C, H; try discriminate.
  - apply Pos.eqb_eq in C. destruct (_ && _) eqn:B; [|discriminate].
    apply andb_true_iff in B as [Lo Hi]. apply Z.leb_le in Lo. apply Z.ltb_lt in Hi.
    injection H as <-. exists 0%N, a. cbn [pathOffset leafAt valueAt]. rewrite C.
    repeat split; try lia; reflexivity.
  - apply andb_true_iff in C as [Len All]. apply N.eqb_eq in Len.
    destruct (N.of_nat j <? extent r)%N eqn:Jb; [|discriminate]. apply N.ltb_lt in Jb.
    destruct (laneOffset el rest i) as [m|] eqn:M; [|discriminate].
    injection H as <-.
    destruct (nth_error xs j) as [u|] eqn:U.
    2: { apply nth_error_None in U. lia. }
    assert (Fu : conforms el u = true).
    { rewrite forallb_forall in All. apply All. now apply nth_error_In in U. }
    destruct (IH el u m Fu M) as [ou [x [Pou [Lx [Bx Em]]]]].
    assert (Pref : forall ys k, k <= List.length ys -> forallb (conforms el) ys = true ->
      fold_right (fun w n => (valueWidth w + n)%N) 0%N (firstn k ys) =
      (N.of_nat k * sizeOf el)%N).
    { induction ys as [|y ys T]; intros [|k] Lk Fy; cbn [firstn fold_right List.length forallb] in Lk, Fy |- *; try lia.
      apply andb_true_iff in Fy as [Hy Ht].
      rewrite (T k ltac:(lia) Ht).
      change (valueWidth y) with (linearWidth y).
      rewrite (linearWidth_conforms el y Hy). rewrite Nat2N.inj_succ, N.mul_succ_l. lia. }
    assert (Jle : j <= List.length xs) by lia.
    exists (N.of_nat j * sizeOf el + ou)%N, x.
    split; [cbn [pathOffset]; rewrite U, Pou, (Pref xs j Jle All); reflexivity|].
    split; [unfold leafAt; cbn [valueAt]; rewrite U; exact Lx|].
    split; [exact Bx|rewrite Em, !N2Z.inj_add, ?N2Z.inj_mul, <- ?nat_N_Z; lia].
Qed.

Definition MaskCovered d (e : PartialEnv) (ws : Writes) : Prop :=
  forall s bit,
    N.testbit (maskAt e (InstanceSlot s)) bit = true ->
    exists k i, slot k = InstanceSlot s /\
      laneCoordinate d k i = Some (Z.of_N bit) /\
      LogTarget ws k i.

Lemma footprint_env_wellTyped d e a v pe :
  (forall k val decl l,
    lookup (partialData e) k = Some val ->
    table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d) = Some decl ->
    shapeOf d (symbol_type decl) = Some l ->
    conforms l val = true) ->
  (match a with
   | RootAt l k => forall decl l0,
       table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d) = Some decl ->
       shapeOf d (symbol_type decl) = Some l0 -> l = l0
   | _ => True end) ->
  store d e a v = Done pe ->
  forall k val decl l,
    lookup (partialData pe) k = Some val ->
    table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d) = Some decl ->
    shapeOf d (symbol_type decl) = Some l ->
    conforms l val = true.
Proof.
  intros Wt Ta St.
  assert (DepOne : forall e0 w e1,
    (forall k val decl l,
      lookup (partialData e0) k = Some val ->
      table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d) = Some decl ->
      shapeOf d (symbol_type decl) = Some l ->
      conforms l val = true) ->
    depositOne d e0 w = Done e1 ->
    forall k val decl l,
      lookup (partialData e1) k = Some val ->
      table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d) = Some decl ->
      shapeOf d (symbol_type decl) = Some l ->
      conforms l val = true).
  { intros e0 w e1 W0 D0 k val decl l Lk D L.
    apply depositOne_lane_exact in D0 as (st & o & off & rw & vr & A0 & O0 & P0 & Dep & Vr & Eff & E1).
    cbn zeta in E1. subst e1.
    assert (Wst : forall k0 val0 decl0 l0,
      lookup (partialData st) k0 = Some val0 ->
      table_lookup symbol_id_eq_dec (slotSymbol k0) (symbol_table d) = Some decl0 ->
      shapeOf d (symbol_type decl0) = Some l0 ->
      conforms l0 val0 = true).
    { unfold allocateSlot in A0. destruct (lookup (partialData e0) _); cbn [next] in A0.
      - injection A0 as <-. exact W0.
      - destruct (table_lookup _ _ _) as [dc|] eqn:Dc; cbn [require next] in A0; [|discriminate].
        destruct (shapeOf _ _) as [lc|] eqn:Lc; cbn [require next] in A0; [|discriminate].
        injection A0 as <-. intros k0 val0 decl0 l0 Lk0 D0' L0'.
        rewrite bindPartial_data in Lk0.
        destruct (lane_slot_dec (slot (leaf (region w))) k0) as [<-|Ne].
        + rewrite lookup_bind in Lk0. injection Lk0 as <-.
          rewrite Dc in D0'. injection D0' as <-. rewrite Lc in L0'. injection L0' as <-.
          clear. induction lc as [p|r el IH]; cbn [zeroValue conforms].
          * apply Pos.eqb_refl.
          * rewrite repeat_length, N2Nat.id, N.eqb_refl. cbn.
            apply forallb_forall. intros x Hx. apply repeat_spec in Hx. now subst.
        + rewrite lookup_other in Lk0 by exact Ne. exact (W0 k0 val0 decl0 l0 Lk0 D0' L0'). }
    rewrite bindPartial_data in Lk.
    destruct (lane_slot_dec (slot (leaf (region w))) k) as [<-|Ne].
    - rewrite lookup_bind in Lk. injection Lk as <-.
      assert (CanConf : forall l0 v0 m0, conforms l0 v0 = true -> conforms l0 (canonicalValue v0 m0) = true).
      { clear. intros l0. induction l0 as [p|r el IH]; intros [x|xs] m0 Cf; cbn in Cf |- *; try discriminate.
        - exact Cf.
        - apply andb_true_iff in Cf as [Len All].
          assert (Go : forall ys off, forallb (conforms el) ys = true ->
            List.length ((fix go ys off := match ys with [] => [] | x :: t =>
              canonicalValue x (N.shiftr m0 off) :: go t (off + valueWidth x)%N end) ys off) = List.length ys /\
            forallb (conforms el) ((fix go ys off := match ys with [] => [] | x :: t =>
              canonicalValue x (N.shiftr m0 off) :: go t (off + valueWidth x)%N end) ys off) = true).
          { induction ys as [|y ys T]; intros off F; cbn in F |- *; auto.
            apply andb_true_iff in F as [Hy Ht]. destruct (T (off + valueWidth y)%N Ht) as [L' F'].
            split; [congruence|now rewrite (IH y _ Hy), F']. }
          destruct (Go xs 0%N All) as [L' F']. rewrite L', Len, F'. reflexivity. }
      apply CanConf.
      apply deposited in Dep as (x & X & _ & _ & _ & Wr).
      unfold writeLeaf in Wr. rewrite O0 in Wr.
      destruct (replaceLeaf _ _ o) as [nw|] eqn:Rep; cbn [option_map] in Wr; [|discriminate].
      injection Wr as <-. rewrite lookup_bind in Vr. injection Vr as <-.
      assert (ReplConf : forall path l0 v0 y0 v0',
        conforms l0 v0 = true ->
        (forall z, leafAt path v0 = Some z -> szWidth y0 = szWidth z) ->
        replaceLeaf path y0 v0 = Some v0' -> conforms l0 v0' = true).
      { clear. intro path. induction path as [|j path IH]; intros [p|r el] [z|zs] y0 v0' C W R;
          cbn in C, R; try discriminate.
        - destruct (Pos.eq_dec _ _); [|discriminate]. injection R as <-.
          cbn [conforms] in C |- *. rewrite (W z eq_refl). exact C.
        - apply andb_true_iff in C as [Len All].
          destruct (nth_error zs j) as [u|] eqn:U; [|discriminate].
          destruct (replaceLeaf path y0 u) as [u'|] eqn:Ru; [|discriminate].
          injection R as <-.
          assert (Fu : conforms el u = true) by (rewrite forallb_forall in All; apply All; now apply nth_error_In in U).
          assert (Fu' : conforms el u' = true).
          { eapply IH; [exact Fu| |exact Ru]. intros z0 Hz0.
            apply W. unfold leafAt; cbn [valueAt]; now rewrite U. }
          assert (Ls : forall (ys : list Value) k0 z0, List.length (setNth k0 z0 ys) = List.length ys)
            by (clear; intros ys; induction ys; destruct k0; cbn; auto).
          assert (As : forall (ys : list Value) k0 z0, forallb (conforms el) ys = true -> conforms el z0 = true ->
            forallb (conforms el) (setNth k0 z0 ys) = true).
          { clear. induction ys as [|a ys T]; intros [|k0] z0 F Z; cbn in F |- *; auto.
            - apply andb_true_iff in F as [_ Ft]. now rewrite Z, Ft.
            - apply andb_true_iff in F as [Fa Ft]. now rewrite Fa, (T k0 z0 Ft Z). }
          cbn [conforms]. rewrite Ls, Len, (As _ _ _ All Fu'). reflexivity. }
      eapply ReplConf; [exact (Wst _ _ _ _ O0 D L)| |exact Rep].
      intros z Hz. unfold readLeaf in X. rewrite O0 in X. rewrite X in Hz.
      injection Hz as <-. reflexivity.
    - rewrite lookup_other in Lk by exact Ne. exact (Wst k val decl l Lk D L). }
  assert (Dep : forall e0 ws e1,
    (forall k val decl l,
      lookup (partialData e0) k = Some val ->
      table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d) = Some decl ->
      shapeOf d (symbol_type decl) = Some l ->
      conforms l val = true) ->
    deposit d e0 ws = Done e1 ->
    forall k val decl l,
      lookup (partialData e1) k = Some val ->
      table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d) = Some decl ->
      shapeOf d (symbol_type decl) = Some l ->
      conforms l val = true).
  { clear -DepOne. intros e0 ws. revert e0. induction ws as [|w ws IH];
      intros e0 e1 W0 D0; cbn [deposit] in D0.
    - injection D0 as <-. exact W0.
    - apply next_done in D0 as [mid [D1 D2]]. exact (IH mid e1 (DepOne _ _ _ W0 D1) D2). }
  destruct a as [la ka|la ba ua|la bsa]; cbn [store] in St.
  - destruct (checked la v) as [x| | | |] eqn:C; cbn [next] in St; try discriminate.
    apply checked_done in C as [<- Fx]. apply conforms_exact in Fx. injection St as <-.
    intros k val decl l Lk D L. unfold bindFull in Lk. rewrite bindPartial_data in Lk.
    destruct (lane_slot_dec ka k) as [->|Ne].
    + rewrite lookup_bind in Lk. injection Lk as <-. rewrite <- (Ta decl l D L). exact Fx.
    + rewrite lookup_other in Lk by exact Ne. exact (Wt k val decl l Lk D L).
  - destruct (prepare (Within la ba ua) v) as [ws| | | |] eqn:P; cbn [next] in St; try discriminate.
    exact (Dep e ws pe Wt St).
  - destruct (prepare (Joined la bsa) v) as [ws| | | |] eqn:P; cbn [next] in St; try discriminate.
    exact (Dep e ws pe Wt St).
Qed.

Fixpoint PairwiseDisjointEffects (es : list EdgeEffect) : Prop :=
  match es with
  | [] => True
  | e :: rest =>
      (forall e', In e' rest -> LogRegionsDisjoint (fst e ++ snd e) (fst e' ++ snd e')) /\
      PairwiseDisjointEffects rest
  end.

Lemma logRegionsDisjoint_sym xs ys :
  LogRegionsDisjoint xs ys -> LogRegionsDisjoint ys xs.
Proof. intros H k i Y X. exact (H k i X Y). Qed.

Lemma pairwiseDisjointEffects_perm es fs :
  Permutation es fs -> PairwiseDisjointEffects es -> PairwiseDisjointEffects fs.
Proof.
  intro P. induction P; cbn [PairwiseDisjointEffects]; auto.
  - intros [H T]. split; [|exact (IHP T)].
    intros e' Ie'. apply H. eapply Permutation_in; [apply Permutation_sym; exact P|exact Ie'].
  - intros [H1 [H2 T]]. split.
    + intros e' [<-|Ie']; [apply logRegionsDisjoint_sym; apply H1; now left|exact (H2 e' Ie')].
    + split; [intros e' Ie'; apply H1; now right|exact T].
Qed.

Theorem effectsDisjoint_of_disjoint_logs d (effects : list EdgeEffect) :
  (forall e, In e effects -> exists f, effectFootprint d e = Done f /\
    MaskCovered d f (fst e ++ snd e)) ->
  PairwiseDisjointEffects effects ->
  effectsDisjoint d effects = Done tt.
Proof.
  intros Foot Disj.
  assert (Hcollect : forall xs,
    (forall e, In e xs -> exists f, effectFootprint d e = Done f /\
      MaskCovered d f (fst e ++ snd e)) ->
    PairwiseDisjointEffects xs ->
    exists fs,
      Cyclith.Runtime.Core.Result.aggregate (map (effectFootprint d) xs) = Done fs /\
      doneFootprints (map (effectFootprint d) xs) = fs /\
      allPairsApart fs = true /\
      (forall f, In f fs -> exists e, In e xs /\ MaskCovered d f (fst e ++ snd e))).
  { clear. induction xs as [|eff rest IH]; intros H Disj.
    - exists []. repeat split; try reflexivity; intros ? [].
    - destruct Disj as [DisjHead DisjRest].
      destruct (H eff (or_introl eq_refl)) as [fe [Hfe Cfe]].
      destruct (IH (fun e He => H e (or_intror He)) DisjRest)
        as [fs [Hagg [Hdone [Hap Cfs]]]].
      exists (fe :: fs).
      cbn [map Cyclith.Runtime.Core.Result.aggregate doneFootprints allPairsApart].
      rewrite Hfe, Hagg, Hdone, Hap. cbn [failure joinFailure].
      split; [reflexivity | split; [reflexivity | split]].
      + rewrite Bool.andb_true_r.
        apply forallb_forall. intros fo Hfo.
        destruct (Cfs fo Hfo) as [eo [Ieo Ceo]].
        unfold footprintsApart. apply forallb_forall. intros [pos val] InE.
        apply N.eqb_eq. apply N.bits_inj. intro bit.
        rewrite N.land_spec, N.bits_0. cbn [fst].
        destruct (N.testbit (maskAt fe (InstanceSlot (symbolOfKey pos))) bit) eqn:M1; [|reflexivity].
        destruct (N.testbit (maskAt fo (InstanceSlot (symbolOfKey pos))) bit) eqn:M2; [|reflexivity].
        exfalso.
        destruct (Cfe (symbolOfKey pos) bit M1) as [k1 [i1 [S1 [Lc1 T1]]]].
        destruct (Ceo (symbolOfKey pos) bit M2) as [k2 [i2 [S2 [Lc2 T2]]]].
        destruct (laneCoordinate_inj d k1 i1 k2 i2 (Z.of_N bit) (eq_trans S1 (eq_sym S2)) Lc1 Lc2)
          as [<- <-].
        exact (DisjHead eo Ieo k1 i1 T1 T2).
      + intros f [<-|Hf]; [exists eff; split; [now left | exact Cfe]|].
        destruct (Cfs f Hf) as [e [Ie Ce]]. exists e; split; [now right | exact Ce]. }
  destruct (Hcollect effects Foot Disj) as [fs [Hagg [Hdone [Hap _]]]].
  unfold effectsDisjoint. rewrite Hagg, Hdone, Hap. reflexivity.
Qed.

(* ---- 6. Write-list mask coverage & design-capacity bridge ---- *)

Lemma layout_laneOffset_exists l v0 :
  conforms l v0 = true ->
  forall b, (b < valueWidth v0)%N ->
  exists tail i, laneOffset l tail i = Some (Z.of_N b).
Proof.
  revert v0. induction l as [p|r el IHl]; intros [z|zs] Cf b Hb; cbn in Cf, Hb; try discriminate.
  - apply Pos.eqb_eq in Cf. exists [], (Z.of_N b).
    cbn [laneOffset].
    assert (B : (0 <=? Z.of_N b)%Z && (Z.of_N b <? Z.pos (packed_width p))%Z = true).
    { apply andb_true_iff. split; [apply Z.leb_le|apply Z.ltb_lt]; lia. }
    rewrite B. reflexivity.
  - apply andb_true_iff in Cf as [Len All]. apply N.eqb_eq in Len.
    assert (Pick : forall ys k,
      forallb (conforms el) ys = true ->
      (k < fold_right (fun w n => (valueWidth w + n)%N) 0%N ys)%N ->
      exists j u (b0 : N),
        nth_error ys j = Some u /\
        (b0 < valueWidth u)%N /\
        (k = N.of_nat j * sizeOf el + b0)%N).
    { induction ys as [|y ys T]; intros k Fy Hk; cbn [firstn fold_right List.length forallb] in Fy, Hk; [lia|].
      apply andb_true_iff in Fy as [Hy Ht].
      assert (Wy : valueWidth y = sizeOf el).
      { change (valueWidth y) with (linearWidth y). exact (linearWidth_conforms el y Hy). }
      destruct (N.lt_ge_cases k (valueWidth y)) as [Lt|Ge].
      - exists 0, y, k. cbn. split; [reflexivity|split; [exact Lt|lia]].
      - destruct (T (k - valueWidth y)%N Ht ltac:(lia)) as [j [u [b0 [Nj [Hb0 Ek]]]]].
        exists (S j), u, b0. split; [exact Nj|]. split; [exact Hb0|].
        rewrite Nat2N.inj_succ, N.mul_succ_l. lia. }
    destruct (Pick zs b All Hb) as [j [u [b0 [Nj [Hb0 Eb]]]]].
    assert (Fu : conforms el u = true).
    { rewrite forallb_forall in All. apply All. now apply nth_error_In in Nj. }
    destruct (IHl u Fu b0 Hb0) as [tail [i Off]].
    assert (Hj : (N.of_nat j <? extent r)%N = true).
    { apply N.ltb_lt. assert (j < List.length zs) by (apply nth_error_Some; congruence). lia. }
    exists (j :: tail), i. cbn [laneOffset]. rewrite Hj, Off. cbn.
    f_equal. rewrite Eb, !N2Z.inj_add, ?N2Z.inj_mul, <- ?nat_N_Z. lia.
Qed.

Lemma deposit_mask_covered d e ws pe :
  (forall k val decl l,
    lookup (partialData e) k = Some val ->
    table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d) = Some decl ->
    shapeOf d (symbol_type decl) = Some l ->
    conforms l val = true) ->
  (forall w, In w ws -> match slot (leaf (region w)) with
    | InstanceSlot s => exists decl l,
        table_lookup symbol_id_eq_dec s (symbol_table d) = Some decl /\
        shapeOf d (symbol_type decl) = Some l
    | LocalSlot _ => True end) ->
  deposit d e ws = Done pe ->
  forall s bit,
    N.testbit (maskAt pe (InstanceSlot s)) bit = true ->
    N.testbit (maskAt e (InstanceSlot s)) bit = true \/
    exists w i, In w ws /\
      slot (leaf (region w)) = InstanceSlot s /\
      laneCoordinate d (leaf (region w)) i = Some (Z.of_N bit) /\
      Covers (region w) (leaf (region w)) i.
Proof.
  revert e. induction ws as [|w rest IH]; intros e Wt Decl Dp s bit M; cbn [deposit] in Dp.
  - injection Dp as <-. left. exact M.
  - apply next_done in Dp as [mid [D1 D2]].
    assert (Wmid : forall k val decl l,
      lookup (partialData mid) k = Some val ->
      table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d) = Some decl ->
      shapeOf d (symbol_type decl) = Some l ->
      conforms l val = true).
    { pose proof (proj1 (depositOne_lane_exact d e w mid) D1) as (st & o & off & rw & vr & A0 & O0 & P0 & Dep & Vr & Eff & Em).
      cbn zeta in Em. subst mid.
      intros k val decl l Lk D L.
      rewrite bindPartial_data in Lk.
      destruct (lane_slot_dec (slot (leaf (region w))) k) as [<-|Ne].
      - rewrite lookup_bind in Lk. injection Lk as <-.
        assert (CanConf : forall l0 v0 m0, conforms l0 v0 = true -> conforms l0 (canonicalValue v0 m0) = true).
        { clear. intros l0. induction l0 as [p|r el IHl]; intros [x|xs] m0 Cf; cbn in Cf |- *; try discriminate; auto.
          apply andb_true_iff in Cf as [Len All].
          assert (Go : forall ys off, forallb (conforms el) ys = true ->
            List.length ((fix go ys off := match ys with [] => [] | x :: t =>
              canonicalValue x (N.shiftr m0 off) :: go t (off + valueWidth x)%N end) ys off) = List.length ys /\
            forallb (conforms el) ((fix go ys off := match ys with [] => [] | x :: t =>
              canonicalValue x (N.shiftr m0 off) :: go t (off + valueWidth x)%N end) ys off) = true).
          { induction ys as [|y ys T]; intros off F; cbn in F |- *; auto.
            apply andb_true_iff in F as [Hy Ht]. destruct (T (off + valueWidth y)%N Ht) as [L' F'].
            split; [congruence|now rewrite (IHl y _ Hy), F']. }
          destruct (Go xs 0%N All) as [L' F']. rewrite L', Len, F'. reflexivity. }
        apply CanConf.
        assert (Wst : conforms l o = true).
        { unfold allocateSlot in A0. destruct (lookup (partialData e) _); cbn [next] in A0.
          - injection A0 as <-. exact (Wt _ _ _ _ O0 D L).
          - destruct (table_lookup _ _ _) as [dc|] eqn:Dc; cbn [require next] in A0; [|discriminate].
            destruct (shapeOf _ _) as [lc|] eqn:Lc; cbn [require next] in A0; [|discriminate].
            injection A0 as <-. rewrite bindPartial_data, lookup_bind in O0. injection O0 as <-.
            injection D as <-. rewrite Lc in L. injection L as <-.
            clear. induction lc as [p|r el IHl]; cbn [zeroValue conforms]; [apply Pos.eqb_refl|].
            rewrite repeat_length, N2Nat.id, N.eqb_refl. cbn.
            apply forallb_forall. intros x Hx. apply repeat_spec in Hx. now subst. }
        apply deposited in Dep as (x & X & _ & _ & _ & Wr).
        unfold writeLeaf in Wr. rewrite O0 in Wr.
        destruct (replaceLeaf _ _ o) as [nw|] eqn:Rep; cbn [option_map] in Wr; [|discriminate].
        injection Wr as <-. rewrite lookup_bind in Vr. injection Vr as <-.
        unfold readLeaf in X. rewrite O0 in X.
        clear -Wst X Rep. revert l o nw Wst X Rep.
        induction (positions (leaf (region w))) as [|j path IHp];
          intros [p|r el] [z|zs] nw C X R; cbn in C, R; try discriminate.
        + destruct (Pos.eq_dec _ _) as [e|]; [|discriminate]. injection R as <-.
          cbn [leafAt valueAt] in X. injection X as <-.
          cbn [conforms szWidth insertBits] in C |- *. exact C.
        + apply andb_true_iff in C as [Len All].
          destruct (nth_error zs j) as [u|] eqn:U; [|discriminate].
          destruct (replaceLeaf path _ u) as [u'|] eqn:Ru; [|discriminate].
          injection R as <-.
          assert (Fu : conforms el u = true) by (rewrite forallb_forall in All; apply All; now apply nth_error_In in U).
          assert (Xu : leafAt path u = Some x).
          { unfold leafAt in X |- *; cbn [valueAt] in X; rewrite U in X; exact X. }
          assert (Ls : forall (ys : list Value) k0 z0, List.length (setNth k0 z0 ys) = List.length ys)
            by (clear; intros ys; induction ys; destruct k0; cbn; auto).
          assert (As : forall (ys : list Value) k0 z0, forallb (conforms el) ys = true -> conforms el z0 = true ->
            forallb (conforms el) (setNth k0 z0 ys) = true).
          { clear. induction ys as [|a ys T]; intros [|k0] z0 F Z; cbn in F |- *; auto.
            - apply andb_true_iff in F as [_ Ft]. now rewrite Z, Ft.
            - apply andb_true_iff in F as [Fa Ft]. now rewrite Fa, (T k0 z0 Ft Z). }
          cbn [conforms]. rewrite Ls, Len, (As _ _ _ All (IHp el u u' Fu Xu Ru)). reflexivity.
      - rewrite lookup_other in Lk by exact Ne.
        unfold allocateSlot in A0. destruct (lookup (partialData e) _); cbn [next] in A0.
        + injection A0 as <-. exact (Wt k val decl l Lk D L).
        + destruct (table_lookup _ _ _); cbn [require next] in A0; [|discriminate].
          destruct (shapeOf _ _); cbn [require next] in A0; [|discriminate].
          injection A0 as <-. rewrite bindPartial_data, lookup_other in Lk by exact Ne.
          exact (Wt k val decl l Lk D L). }
    destruct (IH mid Wmid (fun w0 H => Decl w0 (or_intror H)) D2 s bit M)
      as [Mm|[w0 [i [InW [Sk [Lc Cv]]]]]].
    2: { right. exists w0, i. split; [now right|]. split; [exact Sk|]. split; [exact Lc|exact Cv]. }
    pose proof (proj1 (depositOne_lane_exact d e w mid) D1) as (st & o & off & rw & vr & A0 & O0 & P0 & Dep & Vr & Eff & Em).
    cbn zeta in Em. subst mid.
    destruct (lane_slot_dec (slot (leaf (region w))) (InstanceSlot s)) as [EqS|Ne].
    { rewrite <- EqS, maskAt_bind_same, N.lor_spec in Mm.
      apply Bool.orb_true_iff in Mm as [Mst|Mw].
      - left. unfold allocateSlot in A0. destruct (lookup (partialData e) _); cbn [next] in A0.
        + injection A0 as <-. rewrite EqS in Mst. exact Mst.
        + destruct (table_lookup _ _ _); cbn [require next] in A0; [|discriminate].
          destruct (shapeOf _ _); cbn [require next] in A0; [|discriminate].
          injection A0 as <-. rewrite maskAt_bind_same, N.bits_0 in Mst. discriminate.
      - right.
        destruct (N.lt_ge_cases bit (off + Z.to_N (startBit (region w)))) as [Lt|Ge].
        + rewrite N.shiftl_spec_low in Mw by exact Lt. discriminate.
        + rewrite N.shiftl_spec_high' in Mw by exact Ge.
          destruct (N.lt_ge_cases (bit - (off + Z.to_N (startBit (region w)))) (N.pos (spanWidth (region w)))) as [InR|Out].
          * apply deposited in Dep as (x & X & _ & Lo & Hi & _).
            pose proof (Decl w (or_introl eq_refl)) as Dw. rewrite EqS in Dw.
            destruct Dw as [decl [l [D L]]].
            assert (Cf : conforms l o = true).
            { unfold allocateSlot in A0. destruct (lookup (partialData e) _); cbn [next] in A0.
              - injection A0 as <-. exact (Wt _ _ _ _ O0 (ltac:(unfold slotSymbol; rewrite EqS; exact D)) L).
              - destruct (table_lookup _ _ _) as [dc|] eqn:Dc; cbn [require next] in A0; [|discriminate].
                destruct (shapeOf _ _) as [lc|] eqn:Lc; cbn [require next] in A0; [|discriminate].
                injection A0 as <-. rewrite bindPartial_data, lookup_bind in O0. injection O0 as <-.
                unfold slotSymbol in Dc. rewrite EqS, D in Dc. injection Dc as <-. rewrite L in Lc. injection Lc as <-.
                clear. induction l as [p|r el IHl]; cbn [zeroValue conforms]; [apply Pos.eqb_refl|].
                rewrite repeat_length, N2Nat.id, N.eqb_refl. cbn.
                apply forallb_forall. intros z Hz. apply repeat_spec in Hz. now subst. }
            unfold readLeaf in X. rewrite O0 in X.
            set (i := (Z.of_N bit - Z.of_N off)%Z).
            exists w, i. split; [now left|]. split; [exact EqS|].
            split.
            -- unfold laneCoordinate. rewrite EqS, D, L.
               rewrite (pathOffset_laneOffset l o (positions (leaf (region w))) i off x Cf P0 X ltac:(unfold bitLimit in Hi; lia)).
               f_equal. lia.
            -- split; [reflexivity|unfold bitLimit in Hi |- *; lia].
          * rewrite N.ones_spec_high in Mw by exact Out. discriminate. }
    { rewrite maskAt_bind_other in Mm by exact Ne.
      left. unfold allocateSlot in A0. destruct (lookup (partialData e) _); cbn [next] in A0.
      - injection A0 as <-. exact Mm.
      - destruct (table_lookup _ _ _); cbn [require next] in A0; [|discriminate].
        destruct (shapeOf _ _); cbn [require next] in A0; [|discriminate].
        injection A0 as <-. rewrite maskAt_bind_other in Mm by exact Ne. exact Mm. }
Qed.

Theorem commitWrites_mask_covered d e ws pe :
  (forall k val decl l,
    lookup (partialData e) k = Some val ->
    table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d) = Some decl ->
    shapeOf d (symbol_type decl) = Some l ->
    conforms l val = true) ->
  (forall a v, In (a, v) ws ->
    match a with
    | RootAt l k => forall decl l0,
        table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d) = Some decl ->
        shapeOf d (symbol_type decl) = Some l0 -> l = l0
    | _ => True end) ->
  (forall a v, In (a, v) ws ->
    match a with
    | RootAt _ k => match slotSymbol k with s => exists decl l,
        table_lookup symbol_id_eq_dec s (symbol_table d) = Some decl /\
        shapeOf d (symbol_type decl) = Some l end
    | _ => forall pieces w, prepare a v = Done pieces -> In w pieces ->
        match slot (leaf (region w)) with
        | InstanceSlot s => exists decl l,
            table_lookup symbol_id_eq_dec s (symbol_table d) = Some decl /\
            shapeOf d (symbol_type decl) = Some l
        | LocalSlot _ => True end
    end) ->
  commitWrites d e ws = Done pe ->
  forall s bit,
    N.testbit (maskAt pe (InstanceSlot s)) bit = true ->
    N.testbit (maskAt e (InstanceSlot s)) bit = true \/
    exists k i, slot k = InstanceSlot s /\
      laneCoordinate d k i = Some (Z.of_N bit) /\
      LogTarget ws k i.
Proof.
  revert e. induction ws as [|[a v] rest IH]; intros e Wt Ta Decl C s bit M; cbn [commitWrites] in C.
  - injection C as <-. left. exact M.
  - apply next_done in C as [mid [St Cr]].
    pose proof (footprint_env_wellTyped d e a v mid Wt (Ta a v (or_introl eq_refl)) St) as Wmid.
    destruct (IH mid Wmid (fun a0 v0 H => Ta a0 v0 (or_intror H))
      (fun a0 v0 H => Decl a0 v0 (or_intror H)) Cr s bit M)
      as [Mm|[k [i [Sk [Lc Lt]]]]].
    2: { right. exists k, i. split; [exact Sk|]. split; [exact Lc|].
         destruct Lt as [w0 [Iw Tw]]. exists w0. split; [now right|exact Tw]. }
    destruct a as [la ka|la ba ua|la bsa]; cbn [store] in St.
    + destruct (checked la v) as [x| | | |] eqn:Ch; cbn [next] in St; try discriminate.
      apply checked_done in Ch as [<- Fx]. apply conforms_exact in Fx.
      injection St as <-. unfold bindFull in Mm.
      destruct (lane_slot_dec ka (InstanceSlot s)) as [EqK|Ne].
      * rewrite <- EqK, maskAt_bind_same in Mm.
        assert (Bnd : (bit < valueWidth v)%N).
        { destruct (N.lt_ge_cases bit (valueWidth v)) as [H|H]; [exact H|].
          unfold fullMask in Mm. rewrite N.ones_spec_high in Mm by exact H. discriminate. }
        pose proof (Decl (RootAt la ka) v (or_introl eq_refl)) as [decl [l [D L]]].
        rewrite EqK in D. cbn [slotSymbol] in D.
        pose proof (Ta (RootAt la ka) v (or_introl eq_refl) decl l ltac:(now rewrite EqK) L) as EqL.
        subst la.
        destruct (layout_laneOffset_exists l v Fx bit Bnd) as [tail [i Off]].
        right. exists {| slot := InstanceSlot s; positions := tail |}, i.
        split; [reflexivity|].
        split; [unfold laneCoordinate; cbn [slot positions]; now rewrite D, L|].
        exists (RootAt l ka, v). split; [now left|].
        cbn [WriteTarget fst snd slot positions]. split; [exact (eq_sym EqK)|now exists (Z.of_N bit)].
      * rewrite maskAt_bind_other in Mm by exact Ne. left. exact Mm.
    + destruct (prepare (Within la ba ua) v) as [pieces| | | |] eqn:P; cbn [next] in St; try discriminate.
      destruct (deposit_mask_covered d e pieces mid Wt
        (fun w Hw => Decl (Within la ba ua) v (or_introl eq_refl) pieces w P Hw) St s bit Mm)
        as [Me|[w [i [InW [Sk [Lc Cv]]]]]]; [left; exact Me|].
      right. exists (leaf (region w)), i. split; [exact Sk|]. split; [exact Lc|].
      exists (Within la ba ua, v). split; [now left|].
      cbn [WriteTarget fst snd]. exists pieces, w. auto.
    + destruct (prepare (Joined la bsa) v) as [pieces| | | |] eqn:P; cbn [next] in St; try discriminate.
      destruct (deposit_mask_covered d e pieces mid Wt
        (fun w Hw => Decl (Joined la bsa) v (or_introl eq_refl) pieces w P Hw) St s bit Mm)
        as [Me|[w [i [InW [Sk [Lc Cv]]]]]]; [left; exact Me|].
      right. exists (leaf (region w)), i. split; [exact Sk|]. split; [exact Lc|].
      exists (Joined la bsa, v). split; [now left|].
      cbn [WriteTarget fst snd]. exists pieces, w. auto.
Qed.

Theorem effectFootprint_mask_covered d (eff : EdgeEffect) f :
  (forall a v, In (a, v) (fst eff ++ snd eff) ->
    match a with
    | RootAt l k => forall decl l0,
        table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d) = Some decl ->
        shapeOf d (symbol_type decl) = Some l0 -> l = l0
    | _ => True end) ->
  (forall a v, In (a, v) (fst eff ++ snd eff) ->
    match a with
    | RootAt _ k => exists decl l,
        table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d) = Some decl /\
        shapeOf d (symbol_type decl) = Some l
    | _ => forall pieces w, prepare a v = Done pieces -> In w pieces ->
        match slot (leaf (region w)) with
        | InstanceSlot s => exists decl l,
            table_lookup symbol_id_eq_dec s (symbol_table d) = Some decl /\
            shapeOf d (symbol_type decl) = Some l
        | LocalSlot _ => True end
    end) ->
  effectFootprint d eff = Done f ->
  MaskCovered d f (fst eff ++ snd eff).
Proof.
  intros Ta Decl F s bit M. unfold effectFootprint in F.
  assert (Wt0 : forall k val decl l,
    lookup (partialData (mkPartialEnv emptyEnv (PositiveMap.empty N) (PositiveMap.empty N))) k = Some val ->
    table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d) = Some decl ->
    shapeOf d (symbol_type decl) = Some l ->
    conforms l val = true).
  { intros [x|x] val decl l Lk; cbn [partialData lookup emptyEnv variables locals] in Lk;
      rewrite PositiveMap.gempty in Lk; discriminate. }
  destruct (commitWrites_mask_covered d _ _ f Wt0 Ta Decl F s bit M) as [M0|Cov].
  - unfold maskAt, maskEntry in M0.
    cbn [partialData partialMasks lookup emptyEnv variables locals] in M0.
    rewrite !PositiveMap.gempty, N.bits_0 in M0. discriminate.
  - exact Cov.
Qed.
