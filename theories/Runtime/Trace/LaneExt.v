From Stdlib Require Import List Lia.
Require Import Cyclith.Runtime.Trace.DriverRegions.
Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Proofs.StorageLaws.
Require Import Cyclith.Activation.Proofs.BitLaws.
Require Import Cyclith.Activation.Proofs.Eval.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Exec.Value.
Require Import Cyclith.Activation.Exec.SzBits.
Require Import Cyclith.Activation.Spec.Storage.
Import ListNotations.

Lemma slotOf_symbol owner s decl k : slotOf owner s decl = Some k ->
  match k with InstanceSlot t | LocalSlot t => s = t end.
Proof.
  unfold slotOf. destruct (value_role decl), (symbol_owner decl); try discriminate.
  all: try match goal with
    | |- context[instance_id_eq_dec ?x ?y] => destruct (instance_id_eq_dec x y)
    end; intros H; inversion H; reflexivity.
Qed.

Lemma slot_layout_unique d owner k l t : WF d ->
  SlotLayout d owner k l -> SlotLayout d owner k t -> l = t.
Proof.
  intros [[U _] _] [s [decl [D [S [h H]]]]] [s' [decl' [D' [S' [h' H']]]]].
  pose proof (slotOf_symbol _ _ _ _ S) as E.
  pose proof (slotOf_symbol _ _ _ _ S') as E'.
  destruct k; subst; assert (decl = decl') by congruence; subst.
  all: eapply unique_layout; eauto.
Qed.

(* Every fitting value has a packed leaf: unpacked extents are nonzero. *)
Lemma fitting_leaf l v : ValueFits l v -> exists path x, leafAt path v = Some x.
Proof.
  revert v. induction l as [p|r el IH]; intros [x|xs] F;
    cbn [ValueFits] in F; try contradiction.
  - exists [],x. reflexivity.
  - destruct F as [L F]. destruct xs as [|v xs].
    + cbn in L. unfold extent in L. lia.
    + inversion F; subst. destruct (IH v ltac:(assumption)) as [path [x X]].
      exists (0%nat :: path),x. exact X.
Qed.

Lemma fitting_value_ext l v w : ValueFits l v -> ValueFits l w ->
  (forall path, leafAt path v = leafAt path w) -> v = w.
Proof.
  revert v w. induction l as [p|r el IH]; intros [x|xs] [y|ys] F G E;
    cbn [ValueFits] in F,G; try contradiction.
  - specialize (E []). cbn [leafAt valueAt] in E. congruence.
  - destruct F as [L F], G as [M G]. f_equal.
    assert (Len : List.length xs = List.length ys) by lia.
    clear L M. revert ys Len G E.
    induction F as [|x xs Fx Fxs IHL]; intros [|y ys] Len G E;
      cbn in Len; try discriminate; [reflexivity|].
    inversion G; subst. f_equal.
    + apply IH; try assumption. intro path. exact (E (0%nat :: path)).
    + apply IHL; try assumption; [lia|].
      intro path. destruct path as [|j path]; [reflexivity|].
      exact (E (S j :: path)).
Qed.

Lemma fitting_readLeaf_ext d owner e f : WF d -> EnvFits d owner e ->
  EnvFits d owner f -> (forall a i, readLane e a i = readLane f a i) ->
  forall a, readLeaf e a = readLeaf f a.
Proof.
  intros W F G E a.
  assert (Present : forall u v, EnvFits d owner u -> EnvFits d owner v ->
    (forall i, readLane u a i = readLane v a i) ->
    forall x, readLeaf u a = Some x -> readLeaf v a = Some x).
  { intros u v U V L x X.
    assert (R : readLane u a 0 = Some (lane (szValue x) 0)).
    { apply readLane_exact. exists x. repeat split; auto; lia. }
    rewrite L in R. apply readLane_exact in R.
    destruct R as [y [Y [B _]]].
    destruct (readLeaf_layout _ _ _ _ _ U X) as [l [p [S [P H]]]].
    destruct (readLeaf_layout _ _ _ _ _ V Y) as [t [q [T [Q K]]]].
    pose proof (slot_layout_unique _ _ _ _ _ W S T) as Eq. subst t.
    assert (p = q) by congruence. subst q.
    assert (Width : szWidth x = szWidth y) by congruence.
    assert (x = y).
    { destruct x as [wx bx], y as [wy bitsy]. cbn in Width. subst wy.
      f_equal. apply lane_ext; [lia|]. intros i Bi.
      specialize (L i). unfold readLane in L. rewrite X,Y in L.
      cbn [szWidth szValue] in L.
      rewrite (proj2 (Z.leb_le _ _) (proj1 Bi)),
        (proj2 (Z.ltb_lt _ _) (proj2 Bi)) in L. now injection L. }
    now subst y. }
  destruct (readLeaf e a) as [x|] eqn:X.
  - symmetry. eapply Present; eauto.
  - destruct (readLeaf f a) as [y|] eqn:Y; [|reflexivity].
    pose proof (Present f e G F (fun i => eq_sym (E a i)) y Y). congruence.
Qed.

Theorem env_lane_ext d owner e f : WF d -> EnvFits d owner e ->
  EnvFits d owner f -> (forall a i, readLane e a i = readLane f a i) ->
  EnvEquiv e f.
Proof.
  intros W F G E.
  pose proof (fitting_readLeaf_ext d owner e f W F G E) as Leaves.
  intro k. destruct (lookup e k) as [v|] eqn:V;
    destruct (lookup f k) as [w|] eqn:T; try reflexivity.
  - destruct (F _ _ V) as [l [L Fits]].
    destruct (G _ _ T) as [t [K Fitw]].
    pose proof (slot_layout_unique _ _ _ _ _ W L K) as Eq. subst t.
    f_equal. eapply fitting_value_ext; [exact Fits|exact Fitw|].
    intro path. specialize (Leaves (Build_LeafAddr k path)).
    unfold readLeaf in Leaves. cbn in Leaves. now rewrite V,T in Leaves.
  - destruct (F _ _ V) as [l [_ Fits]].
    destruct (fitting_leaf l v Fits) as [path [x X]].
    specialize (Leaves (Build_LeafAddr k path)).
    unfold readLeaf in Leaves. cbn in Leaves. rewrite V,T,X in Leaves. discriminate.
  - destruct (G _ _ T) as [l [_ Fits]].
    destruct (fitting_leaf l w Fits) as [path [x X]].
    specialize (Leaves (Build_LeafAddr k path)).
    unfold readLeaf in Leaves. cbn in Leaves. rewrite V,T,X in Leaves. discriminate.
Qed.

Lemma lane_layout d owner k l a i n : WF d -> SlotLayout d owner k l ->
  slot a = k -> laneCoordinate d a i = Some n ->
  laneOffset l (positions a) i = Some n.
Proof.
  intros [[U _] _] [s [decl [D [S [h H]]]]] A C.
  unfold laneCoordinate in C. rewrite A in C.
  destruct k as [t|t]; [|discriminate].
  apply slotOf_instance_symbol in S. subst t. rewrite D in C.
  destruct (shapeOf d (symbol_type decl)) as [other|] eqn:L; [|discriminate].
  unfold shapeOf in L. apply layoutOf_sound in L.
  assert (l = other) by (eapply unique_layout; eauto). now subst other.
Qed.

Lemma leaf_laneOffset l path p i : layoutAt path l = Some (Packed p) ->
  (0 <= i < Z.pos (packed_width p))%Z ->
  exists n, laneOffset l path i = Some n.
Proof.
  revert l. induction path as [|j path IH]; intros [q|r el] L B;
    cbn [layoutAt laneOffset] in *; try discriminate.
  - inversion L; subst q. rewrite (proj2 (Z.leb_le _ _) (proj1 B)),
      (proj2 (Z.ltb_lt _ _) (proj2 B)). exists i. reflexivity.
  - destruct (N.of_nat j <? extent r)%N; [|discriminate].
    destruct (IH el L B) as [n N]. rewrite N. eexists. reflexivity.
Qed.

Lemma lane_present_coord d owner e a i b : WF d -> EnvFits d owner e ->
  (forall s, slot a <> LocalSlot s) -> readLane e a i = Some b ->
  exists n l, SlotLayout d owner (slot a) l /\
    laneOffset l (positions a) i = Some n.
Proof.
  intros W F _ R. apply readLane_exact in R. destruct R as [x [X [B _]]].
  destruct (readLeaf_layout _ _ _ _ _ F X) as [l [p [S [L E]]]].
  rewrite E in B. destruct (leaf_laneOffset l (positions a) p i L B) as [n N].
  exists n,l. auto.
Qed.
