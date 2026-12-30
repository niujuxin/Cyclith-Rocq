From Stdlib Require Import List Bool NArith ZArith FMapPositive Lia Sorting.Sorted SetoidList.
From Cyclith.Activation.Masked Require Import
  MonoLayout MonoResult LaneLaws StorageLaws.
From Cyclith.Activation.Proofs Require Import StorageLaws Operands.
From Cyclith.Activation.Exec Require Import Prepare.
From Cyclith.Runtime.Comb Require Import
  Publication Frame DriverResult DriverGrowth SettlingBridge.
From Cyclith.Runtime.Edge Require Import EdgePhaseBase EdgePhase Canonical.
Import ListNotations.

(* ---- 1. Value & mask observational helpers ---- *)

Lemma linearWidth_eq_valueWidth v : linearWidth v = valueWidth v.
Proof.
  revert v. fix IH 1. intros [b|xs]; cbn; [reflexivity|].
  induction xs as [|x xs T]; cbn; [reflexivity|].
  now rewrite IH, T.
Qed.

Lemma linearValue_high v bit :
  (linearWidth v <= bit)%N -> N.testbit (linearValue v) bit = false.
Proof.
  revert v bit. fix IH 1.
  intros [b|xs] bit H; cbn [linearWidth linearValue] in H |- *.
  - pose proof (bits.unsigned_range (szValue b) ltac:(lia)) as Hr.
    destruct (N.eq_dec (Z.to_N (Zmod.unsigned (szValue b))) 0) as [Z0|Nz].
    + rewrite Z0. apply N.bits_0.
    + apply N.bits_above_log2.
      rewrite <- N.log2_lt_pow2 by (now apply N.neq_0_lt_0).
      apply N.lt_le_trans with (Z.to_N (2 ^ Z.pos (szWidth b))).
      * apply Z2N.inj_lt; [exact (proj1 Hr)|apply Z.pow_nonneg; lia|exact (proj2 Hr)].
      * rewrite Z2N.inj_pow by lia. cbn [Z.to_N]. apply N.pow_le_mono_r; lia.
  - revert bit H. induction xs as [|x xs T]; intros bit H; cbn [fold_right] in H |- *.
    + apply N.bits_0.
    + rewrite N.lor_spec, N.shiftl_spec_high' by lia.
      rewrite (IH x bit) by lia.
      rewrite (T (bit - linearWidth x)%N) by lia. reflexivity.
Qed.

Lemma valueLaneLe_mask_agree v1 m1 v2 m2 :
  ValueLaneLe v1 m1 v2 m2 -> ValueLaneLe v2 m2 v1 m1 ->
  forall bit, (bit < valueWidth v1)%N ->
    N.testbit m1 bit = N.testbit m2 bit.
Proof.
  revert v1 m1 v2 m2. fix IH 1.
  intros [x|xs] m1 [y|ys] m2 H12 H21 bit B; cbn in H12, H21, B; try contradiction.
  - destruct H12 as [W12 B12], H21 as [_ B21].
    destruct (N.testbit m1 bit) eqn:E1; destruct (N.testbit m2 bit) eqn:E2; auto.
    + pose proof (B12 (Z.of_N bit) ltac:(lia)) as H. rewrite N2Z.id in H.
      rewrite (proj1 (H E1)) in E2. discriminate.
    + pose proof (B21 (Z.of_N bit) ltac:(lia)) as H. rewrite N2Z.id in H.
      rewrite (proj1 (H E2)) in E1. discriminate.
  - assert (G : forall as1 as2 off bit0,
      (fix go (as1 as2 : list Value) (off : N) : Prop :=
        match as1, as2 with
        | [], [] => True
        | a :: t1, b :: t2 =>
            ValueLaneLe a (N.shiftr m1 off) b (N.shiftr m2 off) /\
            go t1 t2 (off + valueWidth a)%N
        | _, _ => False
        end) as1 as2 off ->
      (fix go (as1 as2 : list Value) (off : N) : Prop :=
        match as1, as2 with
        | [], [] => True
        | a :: t1, b :: t2 =>
            ValueLaneLe a (N.shiftr m2 off) b (N.shiftr m1 off) /\
            go t1 t2 (off + valueWidth a)%N
        | _, _ => False
        end) as2 as1 off ->
      (bit0 < fold_right (fun v n => (valueWidth v + n)%N) 0%N as1)%N ->
      N.testbit m1 (off + bit0) = N.testbit m2 (off + bit0)).
    { induction as1 as [|a t1 T]; intros [|b t2] off bit0 P12 P21 B0;
        cbn in P12, P21, B0; try contradiction; [lia|].
      destruct P12 as [A12 R12], P21 as [A21 R21].
      destruct (N.lt_ge_cases bit0 (valueWidth a)) as [Lt|Ge].
      - pose proof (IH _ _ _ _ A12 A21 bit0 Lt) as Eq.
        rewrite !N.shiftr_spec' in Eq.
        now replace (bit0 + off)%N with (off + bit0)%N in Eq by lia.
      - assert (Wa : valueWidth b = valueWidth a) by exact (valueLaneLe_width _ _ _ _ A21).
        rewrite Wa in R21.
        specialize (T t2 (off + valueWidth a)%N (bit0 - valueWidth a)%N R12 R21 ltac:(cbn [fold_right] in B0; lia)).
        now replace (off + valueWidth a + (bit0 - valueWidth a))%N with (off + bit0)%N in T by lia. }
    specialize (G xs ys 0%N bit H12 H21 B). now rewrite !N.add_0_l in G.
Qed.

Lemma valueLaneLe_canonical_eq v1 m1 v2 m2 :
  ValueLaneLe v1 m1 v2 m2 -> ValueLaneLe v2 m2 v1 m1 ->
  canonicalValue v1 m1 = canonicalValue v2 m2.
Proof.
  revert v1 m1 v2 m2. fix IH 1.
  intros [x|xs] m1 [y|ys] m2 H12 H21; cbn in H12, H21 |- *; try contradiction.
  - destruct H12 as [W12 B12], H21 as [_ B21].
    destruct x as [wx vx], y as [wy vy]. cbn in W12. subst wy.
    f_equal. apply (f_equal (Build_SzBits wx)).
    apply Zmod.unsigned_inj.
    rewrite !bits.unsigned_of_Z.
    apply Z.bits_inj; intro i.
    destruct (Z_lt_ge_dec i 0) as [Neg|Ge].
    + now rewrite !Z.testbit_neg_r by exact Neg.
    + destruct (Z_lt_ge_dec i (Z.pos wx)) as [Lt|Hi].
      * rewrite !Z.mod_pow2_bits_low by lia.
        rewrite !Z.land_spec, !Z.testbit_of_N' by lia.
        destruct (N.testbit m1 (Z.to_N i)) eqn:E1;
        destruct (N.testbit m2 (Z.to_N i)) eqn:E2;
        rewrite ?Bool.andb_false_r, ?Bool.andb_true_r; auto.
        -- exact (proj2 (B12 i ltac:(cbn [szWidth]; lia) E1)).
        -- exfalso. pose proof (proj1 (B12 i ltac:(cbn [szWidth]; lia) E1)). congruence.
        -- exfalso. pose proof (proj1 (B21 i ltac:(cbn [szWidth]; lia) E2)). congruence.
      * rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
  - f_equal.
    assert (G : forall as1 as2 off,
      (fix go (as1 as2 : list Value) (off : N) : Prop :=
        match as1, as2 with
        | [], [] => True
        | a :: t1, b :: t2 =>
            ValueLaneLe a (N.shiftr m1 off) b (N.shiftr m2 off) /\
            go t1 t2 (off + valueWidth a)%N
        | _, _ => False
        end) as1 as2 off ->
      (fix go (as1 as2 : list Value) (off : N) : Prop :=
        match as1, as2 with
        | [], [] => True
        | a :: t1, b :: t2 =>
            ValueLaneLe a (N.shiftr m2 off) b (N.shiftr m1 off) /\
            go t1 t2 (off + valueWidth a)%N
        | _, _ => False
        end) as2 as1 off ->
      (fix go xs offset := match xs with [] => []
        | x :: rest => canonicalValue x (N.shiftr m1 offset) :: go rest (offset + valueWidth x)%N end) as1 off =
      (fix go xs offset := match xs with [] => []
        | x :: rest => canonicalValue x (N.shiftr m2 offset) :: go rest (offset + valueWidth x)%N end) as2 off).
    { induction as1 as [|a t1 T]; intros [|b t2] off P12 P21;
        cbn in P12, P21 |- *; try contradiction; auto.
      destruct P12 as [A12 R12], P21 as [A21 R21].
      f_equal.
      - exact (IH _ _ _ _ A12 A21).
      - rewrite <- (valueLaneLe_width _ _ _ _ A12) in R21 |- *.
        exact (T t2 (off + valueWidth a)%N R12 R21). }
    exact (G xs ys 0%N H12 H21).
Qed.

Lemma valueLaneLe_of_conforms_observations l v1 v2 m1 m2 :
  conforms l v1 = true -> conforms l v2 = true ->
  (forall bit, (bit < valueWidth v1)%N ->
    N.testbit m1 bit = true ->
    N.testbit m2 bit = true /\
    N.testbit (linearValue v1) bit = N.testbit (linearValue v2) bit) ->
  ValueLaneLe v1 m1 v2 m2.
Proof.
  revert v1 v2 m1 m2. induction l as [p|r el IH];
    intros [x|xs] [y|ys] m1 m2 C1 C2 Obs; cbn in C1, C2; try discriminate.
  - apply Pos.eqb_eq in C1. apply Pos.eqb_eq in C2.
    cbn [ValueLaneLe]. split; [congruence|].
    intros i Hi Hm1.
    pose proof (Obs (Z.to_N i) ltac:(cbn [valueWidth]; lia) Hm1) as [Hm2 Eq].
    split; [exact Hm2|].
    cbn [linearValue] in Eq.
    unfold lane.
    pose proof (bits.unsigned_range (szValue x) ltac:(lia)) as Hx.
    pose proof (bits.unsigned_range (szValue y) ltac:(lia)) as Hy.
    rewrite <- (Z2N.id (Zmod.unsigned (szValue x))) by exact (proj1 Hx).
    rewrite <- (Z2N.id (Zmod.unsigned (szValue y))) by exact (proj1 Hy).
    rewrite !Z.testbit_of_N' by lia. exact Eq.
  - apply andb_true_iff in C1 as [Len1 All1]. apply N.eqb_eq in Len1.
    apply andb_true_iff in C2 as [Len2 All2]. apply N.eqb_eq in Len2.
    cbn [ValueLaneLe].
    assert (EqLen : List.length xs = List.length ys) by lia.
    assert (Go : forall as1 as2 off,
      List.length as1 = List.length as2 ->
      forallb (conforms el) as1 = true ->
      forallb (conforms el) as2 = true ->
      (forall bit, (bit < fold_right (fun v n => (valueWidth v + n)%N) 0%N as1)%N ->
        N.testbit (N.shiftr m1 off) bit = true ->
        N.testbit (N.shiftr m2 off) bit = true /\
        N.testbit (fold_right (fun x n => N.lor (linearValue x) (N.shiftl n (linearWidth x))) 0%N as1) bit =
        N.testbit (fold_right (fun x n => N.lor (linearValue x) (N.shiftl n (linearWidth x))) 0%N as2) bit) ->
      (fix go (as1 as2 : list Value) (off : N) : Prop :=
        match as1, as2 with
        | [], [] => True
        | a :: t1, b :: t2 =>
            ValueLaneLe a (N.shiftr m1 off) b (N.shiftr m2 off) /\
            go t1 t2 (off + valueWidth a)%N
        | _, _ => False
        end) as1 as2 off).
    { induction as1 as [|a t1 T]; intros [|b t2] off L0 F1 F2 O0;
        cbn [List.length] in L0; try discriminate; [exact I|].
      cbn [forallb] in F1, F2.
      apply andb_true_iff in F1 as [Fa Ft1].
      apply andb_true_iff in F2 as [Fb Ft2].
      assert (Wa : valueWidth a = valueWidth b).
      { rewrite <- (linearWidth_eq_valueWidth a), <- (linearWidth_eq_valueWidth b).
        now rewrite (linearWidth_conforms el a Fa), (linearWidth_conforms el b Fb). }
      split.
      - eapply IH; [exact Fa|exact Fb|].
        intros bit Bit Hm1.
        pose proof (O0 bit ltac:(cbn [fold_right]; lia) Hm1) as [Hm2 Eq].
        split; [exact Hm2|].
        cbn [fold_right] in Eq.
        rewrite (linearWidth_eq_valueWidth a), (linearWidth_eq_valueWidth b), <- Wa in Eq.
        rewrite !N.lor_spec, !N.shiftl_spec_low in Eq by lia.
        now rewrite !Bool.orb_false_r in Eq.
      - apply T; [lia|exact Ft1|exact Ft2|].
        intros bit Bit Hm1.
        rewrite N.shiftr_spec' in Hm1.
        assert (Hm1' : N.testbit (N.shiftr m1 off) (valueWidth a + bit) = true).
        { rewrite N.shiftr_spec'. now replace (valueWidth a + bit + off)%N with (bit + (off + valueWidth a))%N by lia. }
        pose proof (O0 (valueWidth a + bit)%N ltac:(cbn [fold_right]; lia) Hm1') as [Hm2 Eq].
        split.
        + rewrite N.shiftr_spec' in Hm2 |- *.
          now replace (bit + (off + valueWidth a))%N with (valueWidth a + bit + off)%N by lia.
        + cbn [fold_right] in Eq.
          rewrite (linearWidth_eq_valueWidth a), (linearWidth_eq_valueWidth b), <- Wa in Eq.
          rewrite !N.lor_spec in Eq.
          rewrite (linearValue_high a (valueWidth a + bit)) in Eq by (rewrite linearWidth_eq_valueWidth; lia).
          rewrite (linearValue_high b (valueWidth a + bit)) in Eq by (rewrite linearWidth_eq_valueWidth, <- Wa; lia).
          rewrite !Bool.orb_false_l in Eq.
          rewrite !N.shiftl_spec_high' in Eq by lia.
          now replace (valueWidth a + bit - valueWidth a)%N with bit in Eq by lia. }
    apply Go; [exact EqLen|exact All1|exact All2|].
    intros bit Bit Hm1. rewrite !N.shiftr_0_r in Hm1 |- *.
    exact (Obs bit Bit Hm1).
Qed.

(* ---- 2. PositiveMap.elements extensionality ---- *)

Lemma sorted_eq_of_InA {A} (lt : positive -> positive -> Prop)
  (Irrefl : forall x, ~ lt x x)
  (Trans : forall x y z, lt x y -> lt y z -> lt x z)
  (l1 l2 : list (positive * A)) :
  Sorted (fun p q => lt (fst p) (fst q)) l1 ->
  Sorted (fun p q => lt (fst p) (fst q)) l2 ->
  (forall p, In p l1 <-> In p l2) ->
  l1 = l2.
Proof.
  revert l2. induction l1 as [|[k1 v1] t1 IH]; intros [|[k2 v2] t2] S1 S2 H.
  - reflexivity.
  - exfalso. pose proof (proj2 (H (k2, v2)) (or_introl eq_refl)). contradiction.
  - exfalso. pose proof (proj1 (H (k1, v1)) (or_introl eq_refl)). contradiction.
  - assert (HdForall : forall (k : positive) (a : A) (l : list (positive * A)),
      Sorted (fun p q => lt (fst p) (fst q)) l ->
      HdRel (fun p q => lt (fst p) (fst q)) (k, a) l ->
      Forall (fun p => lt k (fst p)) l).
    { intros k a l. revert k a. induction l as [|[k0 v0] l IHl]; intros k a Sl Hl; [constructor|].
      inversion Hl as [|? ? R]; subst. inversion Sl as [|? ? Sl' Hr']; subst. cbn in R.
      constructor; [exact R|].
      apply (IHl k a Sl').
      destruct l as [|[k3 v3] l']; [constructor|].
      inversion Hr' as [|? ? R2]; subst. constructor. cbn in R2 |- *. exact (Trans _ _ _ R R2). }
    inversion S1 as [|? ? St1 Hr1]; subst.
    inversion S2 as [|? ? St2 Hr2]; subst.
    assert (Hd1 : Forall (fun p => lt k1 (fst p)) t1) by exact (HdForall k1 v1 t1 St1 Hr1).
    assert (Hd2 : Forall (fun p => lt k2 (fst p)) t2) by exact (HdForall k2 v2 t2 St2 Hr2).
    assert (I1 : (k1, v1) = (k2, v2) \/ In (k1, v1) t2).
    { destruct (proj1 (H (k1, v1)) (or_introl eq_refl)) as [E|In2]; [left; congruence|right; exact In2]. }
    assert (I2 : (k2, v2) = (k1, v1) \/ In (k2, v2) t1).
    { destruct (proj2 (H (k2, v2)) (or_introl eq_refl)) as [E|In1]; [left; congruence|right; exact In1]. }
    assert (Eq : (k1, v1) = (k2, v2)).
    { destruct I1 as [E|In2]; [exact E|].
      destruct I2 as [E|In1]; [symmetry; exact E|].
      exfalso. rewrite Forall_forall in Hd1, Hd2.
      specialize (Hd2 _ In2). specialize (Hd1 _ In1). cbn in Hd1, Hd2.
      exact (Irrefl k1 (Trans _ _ _ Hd1 Hd2)). }
    injection Eq as <- <-. f_equal.
    apply IH; [exact St1|exact St2|].
    intro p. split; intro Hp.
    + destruct (proj1 (H p) (or_intror Hp)) as [<-|In2]; [|exact In2].
      exfalso. rewrite Forall_forall in Hd1. specialize (Hd1 _ Hp). cbn in Hd1.
      exact (Irrefl _ Hd1).
    + destruct (proj2 (H p) (or_intror Hp)) as [<-|In1]; [|exact In1].
      exfalso. rewrite Forall_forall in Hd2. specialize (Hd2 _ Hp). cbn in Hd2.
      exact (Irrefl _ Hd2).
Qed.

Lemma positiveMap_elements_ext {A} (m1 m2 : PositiveMap.t A) :
  (forall k, PositiveMap.find k m1 = PositiveMap.find k m2) ->
  PositiveMap.elements m1 = PositiveMap.elements m2.
Proof.
  intro F.
  apply (sorted_eq_of_InA PositiveMap.E.lt
    (fun x H => PositiveMap.E.lt_not_eq x x H eq_refl)
    (fun x y z => PositiveMap.E.lt_trans x y z)).
  - exact (PositiveMap.elements_3 m1).
  - exact (PositiveMap.elements_3 m2).
  - intros [k v]. split; intro Hin.
    + apply PositiveMap.elements_complete in Hin. rewrite F in Hin.
      now apply PositiveMap.elements_correct.
    + apply PositiveMap.elements_complete in Hin. rewrite <- F in Hin.
      now apply PositiveMap.elements_correct.
Qed.

(* ---- 3. MasksBounded and ObsEqEnv ---- *)

Definition MasksBounded (e : PartialEnv) : Prop :=
  forall k v bit,
    lookup (partialData e) k = Some v ->
    (valueWidth v <= bit)%N ->
    N.testbit (maskAt e k) bit = false.

Lemma masksBounded_partialEnter_of_widths (m : PartialHMap) :
  (forall k v mv,
    PositiveMap.find k (variables (treeData m)) = Some v ->
    PositiveMap.find k (variables (treeMasks m)) = Some mv ->
    (linearWidth mv <= linearWidth v)%N) ->
  MasksBounded (partialEnter m).
Proof.
  intros W [s|s] v bit Lk Hbit.
  - unfold maskAt, maskEntry. cbn [lookup partialData partialMasks partialEnter] in Lk |- *.
    rewrite Lk. rewrite PositiveMap.gmapi.
    destruct (PositiveMap.find (symbolKey s) (variables (treeMasks m))) as [mv|] eqn:Fm.
    + apply linearValue_high.
      pose proof (W (symbolKey s) v mv Lk Fm) as Hw.
      rewrite (linearWidth_eq_valueWidth mv).
      rewrite (linearWidth_eq_valueWidth mv), (linearWidth_eq_valueWidth v) in Hw. lia.
    + unfold fullMask. apply N.ones_spec_high. exact Hbit.
  - unfold lookup, partialData, partialEnter in Lk. cbn in Lk.
    rewrite PositiveMap.gempty in Lk. discriminate.
Qed.

Definition ObsEqEnv (e1 e2 : PartialEnv) : Prop :=
  (forall k, lookup (partialData e1) k = lookup (partialData e2) k) /\
  (forall k v, lookup (partialData e1) k = Some v ->
    forall bit, (bit < valueWidth v)%N ->
      N.testbit (maskAt e1 k) bit = N.testbit (maskAt e2 k) bit).

Lemma obsEqEnv_maskAt_eq e1 e2 :
  MasksBounded e1 -> MasksBounded e2 -> ObsEqEnv e1 e2 ->
  forall k, maskAt e1 k = maskAt e2 k.
Proof.
  intros B1 B2 [L M] k. apply N.bits_inj; intro bit.
  destruct (lookup (partialData e1) k) as [v|] eqn:E1.
  - assert (E2 : lookup (partialData e2) k = Some v) by (rewrite <- L; exact E1).
    destruct (N.lt_ge_cases bit (valueWidth v)) as [Lt|Ge].
    + exact (M k v E1 bit Lt).
    + rewrite (B1 k v bit E1 Ge), (B2 k v bit E2 Ge). reflexivity.
  - assert (E2 : lookup (partialData e2) k = None) by (rewrite <- L; exact E1).
    unfold maskAt. rewrite E1, E2. reflexivity.
Qed.

Lemma masksBounded_bindPartial e k v m :
  MasksBounded e ->
  (forall bit, (valueWidth v <= bit)%N -> N.testbit m bit = false) ->
  MasksBounded (bindPartial e k v m).
Proof.
  intros B Hm j w bit Lj Hbit.
  destruct (lane_slot_dec k j) as [<-|Ne].
  - rewrite bindPartial_data, lookup_bind in Lj. injection Lj as <-.
    rewrite maskAt_bind_same. exact (Hm bit Hbit).
  - rewrite bindPartial_data, lookup_other in Lj by exact Ne.
    rewrite maskAt_bind_other by exact Ne.
    exact (B j w bit Lj Hbit).
Qed.

Lemma masksBounded_freshPartial e :
  MasksBounded e -> MasksBounded (freshPartial e).
Proof.
  intros B k v bit Lk Hbit.
  destruct k as [s|s].
  - exact (B (InstanceSlot s) v bit Lk Hbit).
  - unfold lookup, freshPartial, freshFrame in Lk. cbn in Lk.
    rewrite PositiveMap.gempty in Lk. discriminate.
Qed.

Lemma masksBounded_allocateSlot d e k se :
  MasksBounded e -> allocateSlot d e k = Done se -> MasksBounded se.
Proof.
  intros B A. unfold allocateSlot in A.
  destruct (lookup (partialData e) k); cbn [next] in A.
  - now injection A as <-.
  - destruct (table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d));
      cbn [require next] in A; [|discriminate].
    destruct (shapeOf d (symbol_type s)); cbn [require next] in A; [|discriminate].
    injection A as <-. apply masksBounded_bindPartial; [exact B|].
    intros bit _. apply N.bits_0.
Qed.

Lemma masksBounded_depositOne d e w pe :
  MasksBounded e -> depositOne d e w = Done pe -> MasksBounded pe.
Proof.
  intros B D. unfold depositOne in D.
  destruct (allocateSlot d e (slot (leaf (region w)))) as [st| | | |] eqn:A;
    cbn [next] in D; try discriminate.
  pose proof (masksBounded_allocateSlot d e _ st B A) as Bst.
  destruct (lookup (partialData st) (slot (leaf (region w)))) as [old|] eqn:Lold;
    cbn [fetch next] in D; try discriminate.
  destruct (pathOffset (positions (leaf (region w))) old) as [off|] eqn:Poff;
    cbn [require next] in D; try discriminate.
  destruct (Prepare.depositOne (partialData st) w) as [after| | | |] eqn:Dep;
    cbn [next] in D; try discriminate.
  destruct (lookup after (slot (leaf (region w)))) as [v|] eqn:Lv;
    cbn [fetch next] in D; try discriminate.
  injection D as <-.
  unfold Prepare.depositOne in Dep.
  destruct (readLeaf (partialData st) (leaf (region w))) as [x|] eqn:Rx;
    cbn [fetch next] in Dep; try discriminate.
  destruct ((Pos.eqb (szWidth (payload w)) (spanWidth (region w)) &&
    Z.leb 0 (startBit (region w)) &&
    Z.leb (bitLimit (region w)) (Z.pos (szWidth x)))%bool) eqn:Chk;
    [|discriminate].
  apply andb_true_iff in Chk as [Chk Blim].
  apply andb_true_iff in Chk as [_ Sb0].
  apply Z.leb_le in Sb0. apply Z.leb_le in Blim.
  assert (Leaf : leafAt (positions (leaf (region w))) old = Some x).
  { unfold readLeaf in Rx. rewrite Lold in Rx. exact Rx. }
  pose proof (pathOffset_leaf_bound _ _ _ _ Leaf Poff) as Pbound.
  assert (Wold : valueWidth v = valueWidth old).
  { clear -Dep Lold Lv.
    unfold writeLeaf in Dep. rewrite Lold in Dep.
    destruct (replaceLeaf (positions (leaf (region w)))
      (insertBits x (startBit (region w)) (payload w)) old) as [nw|] eqn:Rep;
      cbn [option_map require] in Dep; [|discriminate].
    injection Dep as <-. rewrite lookup_bind in Lv. injection Lv as <-.
    exact (replaceLeaf_valueWidth _ _ _ _ Rep). }
  apply masksBounded_bindPartial; [exact Bst|].
  intros bit Hbit.
  rewrite canonicalValue_width, Wold in Hbit.
  rewrite N.lor_spec.
  rewrite (Bst _ old bit Lold Hbit). cbn [orb].
  rewrite N.shiftl_spec_high' by (unfold bitLimit in Blim; lia).
  apply N.ones_spec_high. unfold bitLimit in Blim. lia.
Qed.

Lemma masksBounded_deposit d e ws pe :
  MasksBounded e -> deposit d e ws = Done pe -> MasksBounded pe.
Proof.
  revert e. induction ws as [|w ws IH]; intros e B D; cbn [deposit] in D.
  - now injection D as <-.
  - destruct (depositOne d e w) as [mid| | | |] eqn:H; cbn [next] in D; try discriminate.
    exact (IH mid (masksBounded_depositOne d e w mid B H) D).
Qed.

Lemma masksBounded_store d e a v pe :
  MasksBounded e -> store d e a v = Done pe -> MasksBounded pe.
Proof.
  intros B S. destruct a as [l k|l b u|l bs]; cbn [store] in S.
  - destruct (checked l v) as [x| | | |]; cbn [next] in S; try discriminate.
    injection S as <-. apply masksBounded_bindPartial; [exact B|].
    intros bit Hbit. apply N.ones_spec_high. exact Hbit.
  - destruct (prepare (Within l b u) v); cbn [next] in S; try discriminate.
    exact (masksBounded_deposit d e _ pe B S).
  - destruct (prepare (Joined l bs) v); cbn [next] in S; try discriminate.
    exact (masksBounded_deposit d e _ pe B S).
Qed.

Lemma masksBounded_commitWrites d e ws pe :
  MasksBounded e -> commitWrites d e ws = Done pe -> MasksBounded pe.
Proof.
  revert e. induction ws as [|[a v] ws IH]; intros e B C; cbn [commitWrites] in C.
  - now injection C as <-.
  - destruct (store d e a v) as [mid| | | |] eqn:S; cbn [next] in C; try discriminate.
    exact (IH mid (masksBounded_store d e a v mid B S) C).
Qed.

Lemma readLeaf_obs_eq e1 e2 lf :
  (forall k, lookup e1 k = lookup e2 k) ->
  readLeaf e1 lf = readLeaf e2 lf.
Proof. intro L. unfold readLeaf. now rewrite L. Qed.

Lemma depositOne_obs_eq e1 e2 w :
  (forall k, lookup e1 k = lookup e2 k) ->
  match Prepare.depositOne e1 w, Prepare.depositOne e2 w with
  | Done a1, Done a2 => forall k, lookup a1 k = lookup a2 k
  | r1, r2 => r1 = r2
  end.
Proof.
  intro L. unfold Prepare.depositOne. rewrite (readLeaf_obs_eq e1 e2 _ L).
  destruct (readLeaf e2 (leaf (region w))) as [x|]; cbn [fetch next]; auto.
  destruct (_ && _ && _); auto.
  unfold writeLeaf. rewrite L.
  destruct (lookup e2 (slot (leaf (region w)))) as [old|]; cbn [require]; auto.
  destruct (replaceLeaf (positions (leaf (region w))) _ old); cbn [option_map require]; auto.
  intro k. destruct (lane_slot_dec (slot (leaf (region w))) k) as [<-|Ne].
  - now rewrite !lookup_bind.
  - rewrite !lookup_other by exact Ne. apply L.
Qed.

Lemma allocateSlot_obs_eq d e1 e2 k :
  MasksBounded e1 -> MasksBounded e2 -> ObsEqEnv e1 e2 ->
  match allocateSlot d e1 k, allocateSlot d e2 k with
  | Done a1, Done a2 => MasksBounded a1 /\ MasksBounded a2 /\ ObsEqEnv a1 a2
  | r1, r2 => r1 = r2
  end.
Proof.
  intros B1 B2 Eq. pose proof (obsEqEnv_maskAt_eq e1 e2 B1 B2 Eq) as Meq.
  destruct Eq as [L M]. unfold allocateSlot. rewrite L.
  destruct (lookup (partialData e2) k) as [v|]; [exact (conj B1 (conj B2 (conj L M)))|].
  destruct (table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d));
    cbn [require next]; auto.
  destruct (shapeOf d (symbol_type s)); cbn [require next]; auto.
  split; [apply masksBounded_bindPartial; [exact B1|intros; apply N.bits_0]|].
  split; [apply masksBounded_bindPartial; [exact B2|intros; apply N.bits_0]|].
  split.
  - intro j. destruct (lane_slot_dec k j) as [<-|Ne].
    + now rewrite !bindPartial_data, !lookup_bind.
    + now rewrite !bindPartial_data, !lookup_other by exact Ne.
  - intros j w _ bit _. destruct (lane_slot_dec k j) as [<-|Ne].
    + now rewrite !maskAt_bind_same.
    + rewrite !maskAt_bind_other by exact Ne. now rewrite Meq.
Qed.

Lemma depositOne_masked_obs_eq d e1 e2 w :
  MasksBounded e1 -> MasksBounded e2 -> ObsEqEnv e1 e2 ->
  match depositOne d e1 w, depositOne d e2 w with
  | Done a1, Done a2 => MasksBounded a1 /\ MasksBounded a2 /\ ObsEqEnv a1 a2
  | r1, r2 => r1 = r2
  end.
Proof.
  intros B1 B2 Eq. unfold depositOne.
  pose proof (allocateSlot_obs_eq d e1 e2 (slot (leaf (region w))) B1 B2 Eq) as Halloc.
  destruct (allocateSlot d e1 (slot (leaf (region w)))) as [s1| | | |] eqn:A1;
  destruct (allocateSlot d e2 (slot (leaf (region w)))) as [s2| | | |] eqn:A2;
    cbn [next]; try (cbn in Halloc; discriminate); auto.
  destruct Halloc as (Bs1 & Bs2 & EqS).
  pose proof (obsEqEnv_maskAt_eq s1 s2 Bs1 Bs2 EqS) as MeqS.
  pose proof (depositOne_obs_eq (partialData s1) (partialData s2) w (proj1 EqS)) as Hdep.
  destruct EqS as [LS _]. rewrite LS.
  destruct (lookup (partialData s2) (slot (leaf (region w)))) as [old|] eqn:Lold;
    cbn [fetch next]; auto.
  destruct (pathOffset (positions (leaf (region w))) old) as [off|] eqn:Poff;
    cbn [require next]; auto.
  destruct (Prepare.depositOne (partialData s1) w) as [d1| | | |] eqn:D1;
  destruct (Prepare.depositOne (partialData s2) w) as [d2| | | |] eqn:D2;
    cbn [next]; try (cbn in Hdep; discriminate); auto.
  rewrite Hdep.
  destruct (lookup d2 (slot (leaf (region w)))) as [v|] eqn:Lv;
    cbn [fetch next]; auto.
  rewrite MeqS.
  split.
  - eapply masksBounded_depositOne; [exact B1|].
    unfold depositOne. rewrite A1. cbn [next]. rewrite LS, Lold. cbn [fetch next].
    rewrite Poff. cbn [require next]. rewrite D1. cbn [next]. rewrite Hdep, Lv. cbn [fetch next].
    now rewrite MeqS.
  - split.
    + eapply masksBounded_depositOne; [exact B2|].
      unfold depositOne. rewrite A2. cbn [next]. rewrite Lold. cbn [fetch next].
      rewrite Poff. cbn [require next]. rewrite D2. cbn [next]. rewrite Lv. cbn [fetch next].
      reflexivity.
    + split.
      * intro j. destruct (lane_slot_dec (slot (leaf (region w))) j) as [<-|Ne].
        -- now rewrite !bindPartial_data, !lookup_bind.
        -- rewrite !bindPartial_data, !lookup_other by exact Ne. apply LS.
      * intros j w0 _ bit _. destruct (lane_slot_dec (slot (leaf (region w))) j) as [<-|Ne].
        -- now rewrite !maskAt_bind_same.
        -- rewrite !maskAt_bind_other by exact Ne. now rewrite MeqS.
Qed.

Lemma deposit_obs_eq d e1 e2 ws :
  MasksBounded e1 -> MasksBounded e2 -> ObsEqEnv e1 e2 ->
  match deposit d e1 ws, deposit d e2 ws with
  | Done a1, Done a2 => MasksBounded a1 /\ MasksBounded a2 /\ ObsEqEnv a1 a2
  | r1, r2 => r1 = r2
  end.
Proof.
  revert e1 e2. induction ws as [|w ws IH]; intros e1 e2 B1 B2 Eq; cbn [deposit]; auto.
  pose proof (depositOne_masked_obs_eq d e1 e2 w B1 B2 Eq) as H.
  destruct (depositOne d e1 w); destruct (depositOne d e2 w);
    cbn [next]; try discriminate; auto.
  destruct H as (Bm1 & Bm2 & EqM). exact (IH _ _ Bm1 Bm2 EqM).
Qed.

Lemma store_obs_eq d e1 e2 a v :
  MasksBounded e1 -> MasksBounded e2 -> ObsEqEnv e1 e2 ->
  match store d e1 a v, store d e2 a v with
  | Done a1, Done a2 => MasksBounded a1 /\ MasksBounded a2 /\ ObsEqEnv a1 a2
  | r1, r2 => r1 = r2
  end.
Proof.
  intros B1 B2 Eq. pose proof (obsEqEnv_maskAt_eq e1 e2 B1 B2 Eq) as Meq.
  destruct a as [l k|l b u|l bs]; cbn [store].
  - destruct (checked l v) as [x| | | |]; cbn [next]; auto.
    unfold bindFull.
    split; [apply masksBounded_bindPartial; [exact B1|intros; apply N.ones_spec_high; lia]|].
    split; [apply masksBounded_bindPartial; [exact B2|intros; apply N.ones_spec_high; lia]|].
    split.
    + intro j. destruct (lane_slot_dec k j) as [<-|Ne].
      * now rewrite !bindPartial_data, !lookup_bind.
      * rewrite !bindPartial_data, !lookup_other by exact Ne. apply (proj1 Eq).
    + intros j w _ bit _. destruct (lane_slot_dec k j) as [<-|Ne].
      * now rewrite !maskAt_bind_same.
      * rewrite !maskAt_bind_other by exact Ne. now rewrite Meq.
  - destruct (prepare (Within l b u) v); cbn [next]; auto.
    exact (deposit_obs_eq d e1 e2 _ B1 B2 Eq).
  - destruct (prepare (Joined l bs) v); cbn [next]; auto.
    exact (deposit_obs_eq d e1 e2 _ B1 B2 Eq).
Qed.

Lemma commitWrites_obs_eq d e1 e2 ws :
  MasksBounded e1 -> MasksBounded e2 -> ObsEqEnv e1 e2 ->
  match commitWrites d e1 ws, commitWrites d e2 ws with
  | Done a1, Done a2 => MasksBounded a1 /\ MasksBounded a2 /\ ObsEqEnv a1 a2
  | r1, r2 => r1 = r2
  end.
Proof.
  revert e1 e2. induction ws as [|[a v] ws IH]; intros e1 e2 B1 B2 Eq; cbn [commitWrites]; auto.
  pose proof (store_obs_eq d e1 e2 a v B1 B2 Eq) as H.
  destruct (store d e1 a v); destruct (store d e2 a v);
    cbn [next]; try discriminate; auto.
  destruct H as (Bm1 & Bm2 & EqM). exact (IH _ _ Bm1 Bm2 EqM).
Qed.

(* ---- 4. PartialEnvObsEq & PartialTreeObsEq ---- *)

Definition PartialEnvObsEq d (e1 e2 : PartialEnv) : Prop :=
  KeysDeclared d e1 /\ LayoutWellTypedEnv d e1 /\ CanonicalEnv e1 /\
  KeysDeclared d e2 /\ LayoutWellTypedEnv d e2 /\ CanonicalEnv e2 /\
  LayoutExtension d e1 e2 /\ LayoutExtension d e2 e1.

Definition PartialTreeObsEq d (s1 s2 : PartialHMap) : Prop :=
  sameSkeleton (treeData s1) (treeData s2) /\
  SnapshotLayoutExt d s1 s2 /\
  SnapshotLayoutExt d s2 s1 /\
  (forall q e, partialNode q s1 = Done e ->
    KeysDeclared d e /\ LayoutWellTypedEnv d e /\ CanonicalEnv e) /\
  (forall q e, partialNode q s2 = Done e ->
    KeysDeclared d e /\ LayoutWellTypedEnv d e /\ CanonicalEnv e).

Lemma partialEnvObsEq_obsEqEnv d e1 e2 :
  PartialEnvObsEq d e1 e2 -> ObsEqEnv e1 e2.
Proof.
  intros (_ & _ & C1 & _ & _ & C2 & L12 & L21).
  split.
  - intro k. pose proof (L12 k) as S12. pose proof (L21 k) as S21.
    unfold SlotExtension in S12, S21.
    destruct (lookup (partialData e1) k) as [v1|] eqn:E1;
    destruct (lookup (partialData e2) k) as [v2|] eqn:E2;
      try contradiction; auto.
    pose proof (C1 k) as CK1. pose proof (C2 k) as CK2.
    unfold CanonicalSlot in CK1, CK2. rewrite E1 in CK1. rewrite E2 in CK2.
    f_equal. rewrite <- CK1, <- CK2.
    exact (valueLaneLe_canonical_eq _ _ _ _ S12 S21).
  - intros k v E1 bit B.
    pose proof (L12 k) as S12. pose proof (L21 k) as S21.
    unfold SlotExtension in S12, S21. rewrite E1 in S12, S21.
    destruct (lookup (partialData e2) k) as [v2|] eqn:E2; [|contradiction].
    exact (valueLaneLe_mask_agree _ _ _ _ S12 S21 bit B).
Qed.

(* ---- 5. Observational invariance of extractPartialOutputs, edgeLocal, edgeTree ---- *)

Lemma projectMap_find vs ms k :
  PositiveMap.find k (projectMap vs ms) =
  match PositiveMap.find k vs with
  | None => None
  | Some v =>
    let m := match PositiveMap.find k ms with Some m => m | None => fullMask v end in
    if N.eqb (N.land m (fullMask v)) (fullMask v) then Some v else None
  end.
Proof.
  unfold projectMap.
  rewrite PositiveMap.fold_1.
  assert (Hnodup : NoDup (map fst (PositiveMap.elements vs))).
  { pose proof (PositiveMap.elements_3w vs) as Nd.
    clear -Nd. induction Nd; [constructor|].
    constructor; [|exact IHNd].
    intro Hin. apply in_map_iff in Hin as [[j w] [E Iw]]. cbn in E. subst j.
    apply H. apply InA_alt. exists (fst x, w). split; [reflexivity|exact Iw]. }
  assert (Go : forall (xs : list (positive * Value)) acc,
    NoDup (map fst xs) ->
    PositiveMap.find k (fold_left (fun a kv =>
      let m := match PositiveMap.find (fst kv) ms with Some m => m | None => fullMask (snd kv) end in
      if N.eqb (N.land m (fullMask (snd kv))) (fullMask (snd kv))
      then PositiveMap.add (fst kv) (snd kv) a else a) xs acc) =
    match find (fun kv => Pos.eqb (fst kv) k) xs with
    | None => PositiveMap.find k acc
    | Some (_, v) =>
      let m := match PositiveMap.find k ms with Some m => m | None => fullMask v end in
      if N.eqb (N.land m (fullMask v)) (fullMask v) then Some v else PositiveMap.find k acc
    end).
  { induction xs as [|[j w] xs IH]; intros acc Nd; cbn [fold_left find fst snd]; [reflexivity|].
    inversion Nd as [|? ? Fresh Nd']; subst.
    rewrite IH by exact Nd'.
    destruct (Pos.eqb j k) eqn:Jk.
    - apply Pos.eqb_eq in Jk. subst j.
      assert (NotF : find (fun kv => Pos.eqb (fst kv) k) xs = None).
      { destruct (find _ xs) as [[j0 w0]|] eqn:F; [|reflexivity].
        apply find_some in F as [I Eq]. apply Pos.eqb_eq in Eq. cbn in Eq. subst j0.
        exfalso. apply Fresh. exact (in_map fst xs (k, w0) I). }
      rewrite NotF.
      destruct (N.eqb _ _); [apply PositiveMap.gss|reflexivity].
    - apply Pos.eqb_neq in Jk.
      destruct (find (fun kv => Pos.eqb (fst kv) k) xs) as [[j0 w0]|];
        destruct (N.eqb _ _); try reflexivity.
      all: rewrite PositiveMap.gso by congruence; reflexivity. }
  rewrite Go by exact Hnodup.
  rewrite PositiveMap.gempty.
  destruct (find (fun kv => Pos.eqb (fst kv) k) (PositiveMap.elements vs)) as [[j w]|] eqn:F.
  - apply find_some in F as [Hin Eq]. apply Pos.eqb_eq in Eq. cbn in Eq. subst j.
    apply PositiveMap.elements_complete in Hin. rewrite Hin. reflexivity.
  - destruct (PositiveMap.find k vs) as [v|] eqn:V; [|reflexivity].
    exfalso. pose proof (find_none _ _ F (k, v) (PositiveMap.elements_correct vs k V)) as Ne.
    cbn in Ne. rewrite Pos.eqb_refl in Ne. discriminate.
Qed.

Lemma symbolKey_symbolOfKey k : symbolKey (symbolOfKey k) = k.
Proof.
  unfold symbolOfKey. cbn [symbolKey].
  pose proof (N.succ_pos_pred k) as E.
  rewrite <- N.succ_pos_spec in E. congruence.
Qed.

Lemma extractPartialOutputs_obs_eq d bs fs :
  PartialEnvObsEq d (partialEnter bs) (partialEnter fs) ->
  forall ports, extractPartialOutputs ports bs = extractPartialOutputs ports fs.
Proof.
  intros Eq ports.
  pose proof (partialEnvObsEq_obsEqEnv d _ _ Eq) as [L M].
  unfold extractPartialOutputs, extractOutputs.
  assert (FindEq : forall k,
    PositiveMap.find k (own (fullProjection (partialEnter bs))) =
    PositiveMap.find k (own (fullProjection (partialEnter fs)))).
  { intro k. unfold fullProjection. cbn [own]. rewrite !projectMap_find.
    specialize (L (InstanceSlot (symbolOfKey k))).
    assert (KeyEq : symbolKey (symbolOfKey k) = k) by exact (symbolKey_symbolOfKey k).
    cbn [lookup partialData] in L.
    replace (PositiveMap.find (symbolKey (symbolOfKey k)) (own (partialData (partialEnter bs))))
      with (PositiveMap.find k (own (partialData (partialEnter bs)))) in L by now rewrite KeyEq.
    replace (PositiveMap.find (symbolKey (symbolOfKey k)) (own (partialData (partialEnter fs))))
      with (PositiveMap.find k (own (partialData (partialEnter fs)))) in L by now rewrite KeyEq.
    rewrite L.
    destruct (PositiveMap.find k (own (partialData (partialEnter fs)))) as [v|] eqn:V;
      [|reflexivity].
    assert (V2 : lookup (partialData (partialEnter fs)) (InstanceSlot (symbolOfKey k)) = Some v).
    { cbn [lookup partialData]. now rewrite KeyEq, V. }
    assert (V1 : lookup (partialData (partialEnter bs)) (InstanceSlot (symbolOfKey k)) = Some v).
    { cbn [lookup partialData]. rewrite KeyEq, L. reflexivity. }
    assert (MaskEq : N.land (maskAt (partialEnter bs) (InstanceSlot (symbolOfKey k))) (fullMask v) =
                     N.land (maskAt (partialEnter fs) (InstanceSlot (symbolOfKey k))) (fullMask v)).
    { apply N.bits_inj; intro bit. rewrite !N.land_spec.
      destruct (N.lt_ge_cases bit (valueWidth v)) as [Lt|Ge].
      - rewrite (M _ v V1 bit Lt). reflexivity.
      - unfold fullMask. rewrite N.ones_spec_high by exact Ge. now rewrite !Bool.andb_false_r. }
    unfold maskAt in MaskEq. rewrite V1, V2 in MaskEq.
    unfold maskEntry in MaskEq. rewrite KeyEq in MaskEq.
    cbn zeta. now rewrite MaskEq. }
  replace (map (fun p => extractOutput p (Node (own (fullProjection (partialEnter bs))) (PositiveMap.empty HMap))) ports)
    with (map (fun p => extractOutput p (Node (own (fullProjection (partialEnter fs))) (PositiveMap.empty HMap))) ports);
    [reflexivity|].
  apply map_ext. intro p. unfold extractOutput. cbn [variables].
  now rewrite FindEq.
Qed.

Lemma isolatedEdge_obs_eq d h p e1 e2 :
  AllSymbolsShaped d ->
  PartialEnvObsEq d e1 e2 ->
  isolatedEdge d h e1 p = isolatedEdge d h e2 p.
Proof.
  intros Hsh (Kd1 & _ & _ & Kd2 & _ & _ & L12 & L21).
  assert (Ctx12 : ContextualStorageLe d e1 e2) by exact (layoutExtension_contextual d e1 e2 L12).
  assert (Ctx21 : ContextualStorageLe d e2 e1) by exact (layoutExtension_contextual d e2 e1 L21).
  assert (Res : forall (r1 r2 : Result EdgeEffect),
    (forall x, r1 = Done x -> r2 = Done x) ->
    (forall x, r2 = Done x -> r1 = Done x) ->
    ResultLe eq r1 r2 -> ResultLe eq r2 r1 -> r1 = r2).
  { intros r1 r2 D12 D21 R12 R21.
    destruct r1 as [x1| | | |]; destruct r2 as [x2| | | |];
      cbn [ResultLe] in R12, R21; try reflexivity;
      try (destruct R12 as [H12|H12]; [discriminate|exact (False_rect _ H12)]);
      try (destruct R21 as [H21|H21]; [discriminate|exact (False_rect _ H21)]).
    symmetry. exact (D12 x1 eq_refl). }
  unfold isolatedEdge.
  apply Res.
  - intros [bs ns] H. apply next_done in H as [[[after bs0] ns0] [A E]]. injection E as <- <-.
    destruct (checked_activation_growth d h p e1 e2 after bs0 ns0 Ctx12 A) as [a' [B _]].
    now rewrite B.
  - intros [bs ns] H. apply next_done in H as [[[after bs0] ns0] [A E]]. injection E as <- <-.
    destruct (checked_activation_growth d h p e2 e1 after bs0 ns0 Ctx21 A) as [a' [B _]].
    now rewrite B.
  - apply resultLe_bind with (R := fun r1 r2 =>
      snd r1 = snd r2 /\ snd (fst r1) = snd (fst r2) /\ LayoutExtension d (fst (fst r1)) (fst (fst r2))).
    + exact (activateFootprintChecked_result d h p e1 e2 Hsh Kd2 L12).
    + intros [[a1 b1] n1] [[a2 b2] n2] [Hn [Hb _]]. cbn in Hn, Hb. subst. apply resultLe_eq_refl.
  - apply resultLe_bind with (R := fun r1 r2 =>
      snd r1 = snd r2 /\ snd (fst r1) = snd (fst r2) /\ LayoutExtension d (fst (fst r1)) (fst (fst r2))).
    + exact (activateFootprintChecked_result d h p e2 e1 Hsh Kd1 L21).
    + intros [[a1 b1] n1] [[a2 b2] n2] [Hn [Hb _]]. cbn in Hn, Hb. subst. apply resultLe_eq_refl.
Qed.

Lemma projectPersistentRows_obs_eq d owner a1 a2 :
  MasksBounded a1 -> MasksBounded a2 -> ObsEqEnv a1 a2 ->
  projectPersistentRows d owner a1 (PositiveMap.elements (own (partialData a1))) =
  projectPersistentRows d owner a2 (PositiveMap.elements (own (partialData a2))).
Proof.
  intros B1 B2 Eq.
  pose proof (obsEqEnv_maskAt_eq a1 a2 B1 B2 Eq) as Meq.
  assert (ElEq : PositiveMap.elements (own (partialData a1)) =
                 PositiveMap.elements (own (partialData a2))).
  { apply positiveMap_elements_ext. intro k.
    pose proof (proj1 Eq (InstanceSlot (symbolOfKey k))) as Lk.
    cbn [lookup partialData] in Lk.
    rewrite (symbolKey_symbolOfKey k) in Lk. exact Lk. }
  rewrite ElEq.
  assert (Go : forall rows,
    projectPersistentRows d owner a1 rows =
    projectPersistentRows d owner a2 rows).
  { induction rows as [|[k v] rest IH]; cbn [projectPersistentRows]; [reflexivity|].
    rewrite IH.
    destruct (projectPersistentRows d owner a2 rest); cbn [next]; try reflexivity.
    destruct (maskedFlopsKeyb d owner (symbolOfKey k)); try reflexivity.
    now rewrite Meq. }
  apply Go.
Qed.

Lemma projectPersistent_obs_eq d owner a1 a2 :
  MasksBounded a1 -> MasksBounded a2 -> ObsEqEnv a1 a2 ->
  projectPersistent d owner a1 = projectPersistent d owner a2.
Proof.
  intros B1 B2 Eq. unfold projectPersistent.
  now rewrite (projectPersistentRows_obs_eq d owner a1 a2 B1 B2 Eq).
Qed.

Lemma replayEffects_obs_eq d e1 e2 effects owner :
  MasksBounded e1 -> MasksBounded e2 -> ObsEqEnv e1 e2 ->
  (take after <- replayEffects d e1 effects; projectPersistent d owner after) =
  (take after <- replayEffects d e2 effects; projectPersistent d owner after).
Proof.
  intros B1 B2 Eq. unfold replayEffects.
  destruct (effectsDisjoint d (canonicalEdgeEffects effects)); cbn [next]; auto.
  rewrite !replayBlocking_concat.
  pose proof (commitWrites_obs_eq d e1 e2 (concat (map fst (canonicalEdgeEffects effects))) B1 B2 Eq) as Hblk.
  destruct (commitWrites d e1 _) as [blk1| | | |];
  destruct (commitWrites d e2 _) as [blk2| | | |];
    cbn [next]; try discriminate; try (cbn in Hblk; congruence).
  destruct Hblk as (Bb1 & Bb2 & EqB).
  rewrite !replayNBA_concat.
  assert (EqF : ObsEqEnv (freshPartial blk1) (freshPartial blk2)).
  { split.
    - intros [s|s]; [exact (proj1 EqB (InstanceSlot s))|reflexivity].
    - intros [s|s] v L bit B.
      + exact (proj2 EqB (InstanceSlot s) v L bit B).
      + unfold lookup, freshPartial, freshFrame in L. cbn in L.
        rewrite PositiveMap.gempty in L. discriminate. }
  pose proof (commitWrites_obs_eq d (freshPartial blk1) (freshPartial blk2)
    (concat (map snd (canonicalEdgeEffects effects)))
    (masksBounded_freshPartial _ Bb1) (masksBounded_freshPartial _ Bb2) EqF) as Hnba.
  destruct (commitWrites d (freshPartial blk1) _) as [a1| | | |];
  destruct (commitWrites d (freshPartial blk2) _) as [a2| | | |];
    cbn [next]; try discriminate; try (cbn in Hnba; congruence).
  destruct Hnba as (Ba1 & Ba2 & EqA).
  exact (projectPersistent_obs_eq d owner a1 a2 Ba1 Ba2 EqA).
Qed.

Lemma edgeLocal_obs_eq d bs fs :
  AllSymbolsShaped d ->
  PartialEnvObsEq d (partialEnter bs) (partialEnter fs) ->
  MasksBounded (partialEnter bs) ->
  MasksBounded (partialEnter fs) ->
  forall j h, edgeLocal d j h bs = edgeLocal d j h fs.
Proof.
  intros Hsh Eq B1 B2 j h. unfold edgeLocal, edgeLocalWith.
  assert (MapEq : map (isolatedEdge d h (partialEnter bs)) (localEdges d j) =
                  map (isolatedEdge d h (partialEnter fs)) (localEdges d j)).
  { apply map_ext. intro p. exact (isolatedEdge_obs_eq d h p _ _ Hsh Eq). }
  rewrite MapEq.
  destruct (aggregate (map (isolatedEdge d h (partialEnter fs)) (localEdges d j))) as [effects| | | |];
    cbn [next]; auto.
  exact (replayEffects_obs_eq d _ _ effects j B1 B2 (partialEnvObsEq_obsEqEnv d _ _ Eq)).
Qed.

Lemma partialEnvObsEq_partialEnter_partialNode p s e bs :
  partialNode p s = Done e ->
  descend p (treeData s) = Some (treeData bs) ->
  treeMasks bs = (match descend p (treeMasks s) with Some m => m | None => emptyTree end) ->
  (forall k, lookup (partialData (partialEnter bs)) k = lookup (partialData e) k) /\
  (forall k, maskAt (partialEnter bs) k = maskAt e k).
Proof.
  intros Pn D M. unfold partialNode in Pn. rewrite D in Pn. cbn [require next] in Pn.
  injection Pn as <-. split.
  - intro k. cbn [lookup partialData partialEnter]. reflexivity.
  - intro k. unfold maskAt, maskEntry. cbn [lookup partialData partialMasks localMasks partialEnter].
    rewrite M.
    destruct (descend p (treeMasks s)) as [ms|].
    + destruct k as [s0|s0].
      * unfold PositiveMap.map. rewrite !PositiveMap.gmapi. reflexivity.
      * reflexivity.
    + destruct k as [s0|s0].
      * cbn [variables emptyTree]. unfold PositiveMap.map. rewrite !PositiveMap.gmapi. reflexivity.
      * reflexivity.
Qed.

Lemma partialEnvObsEq_at_path d s1 s2 p bs fs :
  PartialTreeObsEq d s1 s2 ->
  descend p (treeData s1) = Some (treeData bs) ->
  treeMasks bs = (match descend p (treeMasks s1) with Some m => m | None => emptyTree end) ->
  descend p (treeData s2) = Some (treeData fs) ->
  treeMasks fs = (match descend p (treeMasks s2) with Some m => m | None => emptyTree end) ->
  PartialEnvObsEq d (partialEnter bs) (partialEnter fs).
Proof.
  intros (Sk & Ext12 & Ext21 & P1 & P2) D1 M1 D2 M2.
  pose proof (Ext12 p) as E12. pose proof (Ext21 p) as E21.
  unfold partialNode in E12, E21. rewrite D1, D2 in E12, E21. cbn [require next] in E12, E21.
  destruct E12 as [_ L12]. destruct E21 as [_ L21].
  assert (Pn1 : partialNode p s1 = Done (mkPartialEnv (enter (treeData bs))
    (PositiveMap.map linearValue (match descend p (treeMasks s1) with Some n => variables n | None => PositiveMap.empty Value end))
    (PositiveMap.empty N))) by (unfold partialNode; now rewrite D1).
  assert (Pn2 : partialNode p s2 = Done (mkPartialEnv (enter (treeData fs))
    (PositiveMap.map linearValue (match descend p (treeMasks s2) with Some n => variables n | None => PositiveMap.empty Value end))
    (PositiveMap.empty N))) by (unfold partialNode; now rewrite D2).
  destruct (P1 _ _ Pn1) as (Kd1 & Wt1 & C1).
  destruct (P2 _ _ Pn2) as (Kd2 & Wt2 & C2).
  destruct (partialEnvObsEq_partialEnter_partialNode p s1 _ bs Pn1 D1 M1) as [Lk1 Mk1].
  destruct (partialEnvObsEq_partialEnter_partialNode p s2 _ fs Pn2 D2 M2) as [Lk2 Mk2].
  repeat split.
  - intros k v H. apply (Kd1 k v). now rewrite <- Lk1.
  - intros k v decl l H. apply (Wt1 k v decl l). now rewrite <- Lk1.
  - intro k. pose proof (C1 k). unfold CanonicalSlot in *. now rewrite Lk1, Mk1.
  - intros k v H. apply (Kd2 k v). now rewrite <- Lk2.
  - intros k v decl l H. apply (Wt2 k v decl l). now rewrite <- Lk2.
  - intro k. pose proof (C2 k). unfold CanonicalSlot in *. now rewrite Lk2, Mk2.
  - intro k. pose proof (L12 k). unfold SlotExtension in *. now rewrite Lk1, Lk2, Mk1, Mk2.
  - intro k. pose proof (L21 k). unfold SlotExtension in *. now rewrite Lk1, Lk2, Mk1, Mk2.
Qed.

Lemma partialTreeObsEq_child d cs fs k c f :
  PartialTreeObsEq d cs fs ->
  partialChild cs k = Done c -> partialChild fs k = Done f ->
  PartialTreeObsEq d c f.
Proof.
  intros (Sk & Ext12 & Ext21 & P1 & P2) Hc Hf.
  unfold partialChild in Hc, Hf.
  destruct (HMap.child (treeData cs) k) as [dc|] eqn:Dc; cbn [fetch next] in Hc; [|discriminate].
  destruct (HMap.child (treeData fs) k) as [df|] eqn:Df; cbn [fetch next] in Hf; [|discriminate].
  injection Hc as <-. injection Hf as <-.
  assert (PnShift : forall q, partialNode q (mkPartialHMap dc
      (match HMap.child (treeMasks cs) k with Some m => m | None => emptyTree end)) =
    partialNode (k :: q) cs).
  { intro q. unfold partialNode. cbn [descend treeData treeMasks]. rewrite Dc.
    destruct (HMap.child (treeMasks cs) k); [reflexivity|].
    destruct q; [reflexivity|]. cbn [descend]. rewrite child_empty. reflexivity. }
  assert (PnShiftF : forall q, partialNode q (mkPartialHMap df
      (match HMap.child (treeMasks fs) k with Some m => m | None => emptyTree end)) =
    partialNode (k :: q) fs).
  { intro q. unfold partialNode. cbn [descend treeData treeMasks]. rewrite Df.
    destruct (HMap.child (treeMasks fs) k); [reflexivity|].
    destruct q; [reflexivity|]. cbn [descend]. rewrite child_empty. reflexivity. }
  split.
  - intro q. unfold pathExists. pose proof (Sk (k :: q)) as Sk'.
    unfold pathExists in Sk'. cbn [descend treeData] in Sk' |- *. now rewrite Dc, Df in Sk'.
  - split.
    + intro q. rewrite PnShift, PnShiftF. exact (Ext12 (k :: q)).
    + split.
      * intro q. rewrite PnShift, PnShiftF. exact (Ext21 (k :: q)).
      * split.
        -- intros q e H. rewrite PnShift in H. exact (P1 (k :: q) e H).
        -- intros q e H. rewrite PnShiftF in H. exact (P2 (k :: q) e H).
Qed.

Lemma edgeTree_obs_eq d cs fs :
  AllSymbolsShaped d ->
  PartialTreeObsEq d cs fs ->
  (forall q e, partialNode q cs = Done e -> MasksBounded e) ->
  (forall q e, partialNode q fs = Done e -> MasksBounded e) ->
  forall fuel h j,
    edgeTree d (fun _ => None) fuel h j cs =
    edgeTree d (fun _ => None) fuel h j fs.
Proof.
  intros Hsh Obs Bc Bf fuel. revert cs fs Obs Bc Bf.
  induction fuel as [|n IH]; intros cs fs Obs Bc Bf h j; cbn [edgeTree]; [reflexivity|].
  destruct (entry d j) as [e|]; [|reflexivity].
  assert (HereEq : edgeLocal d j h cs = edgeLocal d j h fs).
  { assert (Pnc : partialNode [] cs = Done (mkPartialEnv (enter (treeData cs))
      (PositiveMap.map linearValue (variables (treeMasks cs))) (PositiveMap.empty N)))
      by reflexivity.
    assert (Pnf : partialNode [] fs = Done (mkPartialEnv (enter (treeData fs))
      (PositiveMap.map linearValue (variables (treeMasks fs))) (PositiveMap.empty N)))
      by reflexivity.
    destruct (partialEnvObsEq_partialEnter_partialNode [] cs _ cs Pnc eq_refl eq_refl) as [Lkc Mkc].
    destruct (partialEnvObsEq_partialEnter_partialNode [] fs _ fs Pnf eq_refl eq_refl) as [Lkf Mkf].
    apply (edgeLocal_obs_eq d cs fs Hsh).
    - exact (partialEnvObsEq_at_path d cs fs [] cs fs Obs eq_refl eq_refl eq_refl eq_refl).
    - intros k v bit L B. rewrite Lkc, Mkc in *. exact (Bc [] _ Pnc k v bit L B).
    - intros k v bit L B. rewrite Lkf, Mkf in *. exact (Bf [] _ Pnf k v bit L B). }
  assert (BelowEq :
    map (fun k => take snapshot <- partialChild cs k;
      take update <- edgeTree d (fun _ => None) n h k snapshot; Done (k, update))
      (selected_children e) =
    map (fun k => take snapshot <- partialChild fs k;
      take update <- edgeTree d (fun _ => None) n h k snapshot; Done (k, update))
      (selected_children e)).
  { apply map_ext. intro k.
    pose proof (proj1 Obs [k]) as Sk. unfold pathExists in Sk. cbn [descend] in Sk.
    unfold partialChild.
    destruct (HMap.child (treeData cs) k) as [dc|] eqn:Dc;
    destruct (HMap.child (treeData fs) k) as [df|] eqn:Df; cbn [fetch next]; auto.
    - pose proof (partialTreeObsEq_child d cs fs k _ _ Obs
        ltac:(unfold partialChild; rewrite Dc; reflexivity)
        ltac:(unfold partialChild; rewrite Df; reflexivity)) as Sub.
      assert (BsubC : forall q e0, partialNode q (mkPartialHMap dc
        (match HMap.child (treeMasks cs) k with Some m => m | None => emptyTree end)) = Done e0 ->
        MasksBounded e0).
      { intros q e0 H. apply (Bc (k :: q) e0).
        unfold partialNode in H |- *. cbn [descend treeData treeMasks] in H |- *. rewrite Dc.
        destruct (HMap.child (treeMasks cs) k); [exact H|].
        destruct q; [exact H|]. cbn [descend] in H. rewrite child_empty in H. exact H. }
      assert (BsubF : forall q e0, partialNode q (mkPartialHMap df
        (match HMap.child (treeMasks fs) k with Some m => m | None => emptyTree end)) = Done e0 ->
        MasksBounded e0).
      { intros q e0 H. apply (Bf (k :: q) e0).
        unfold partialNode in H |- *. cbn [descend treeData treeMasks] in H |- *. rewrite Df.
        destruct (HMap.child (treeMasks fs) k); [exact H|].
        destruct q; [exact H|]. cbn [descend] in H. rewrite child_empty in H. exact H. }
      now rewrite (IH _ _ Sub BsubC BsubF h k).
    - exfalso. destruct (proj1 Sk (ex_intro _ dc eq_refl)); discriminate.
    - exfalso. destruct (proj2 Sk (ex_intro _ df eq_refl)); discriminate. }
  now rewrite HereEq, BelowEq.
Qed.

(* ---- 6. Bridge from SnapshotRefines ---- *)

Lemma partialTreeObsEq_of_mutual_refines d s1 s2 :
  sameSkeleton (treeData s1) (treeData s2) ->
  SameKeyWidths s1 s2 ->
  SnapshotRefines s1 s2 ->
  SnapshotRefines s2 s1 ->
  (forall q e, partialNode q s1 = Done e ->
    KeysDeclared d e /\ LayoutWellTypedEnv d e /\ CanonicalEnv e) ->
  (forall q e, partialNode q s2 = Done e ->
    KeysDeclared d e /\ LayoutWellTypedEnv d e /\ CanonicalEnv e) ->
  PartialTreeObsEq d s1 s2.
Proof.
  intros Sk W R12 R21 P1 P2.
  assert (ObsDir : forall a b,
    sameSkeleton (treeData a) (treeData b) ->
    SameKeyWidths a b ->
    SnapshotRefines a b ->
    (forall q e, partialNode q a = Done e ->
      KeysDeclared d e /\ LayoutWellTypedEnv d e /\ CanonicalEnv e) ->
    (forall q e, partialNode q b = Done e ->
      KeysDeclared d e /\ LayoutWellTypedEnv d e /\ CanonicalEnv e) ->
    SnapshotLayoutExt d a b).
  { intros a b SkAB WAB RAB Pa Pb path.
    pose proof (SkAB path) as SkP. unfold pathExists in SkP.
    unfold partialNode.
    destruct (descend path (treeData a)) as [na|] eqn:Da;
    destruct (descend path (treeData b)) as [nb|] eqn:Db; cbn [require next]; auto.
    - assert (Pna : partialNode path a = Done (mkPartialEnv (enter na)
        (PositiveMap.map linearValue (match descend path (treeMasks a) with Some m => variables m | None => PositiveMap.empty Value end))
        (PositiveMap.empty N))) by (unfold partialNode; now rewrite Da).
      assert (Pnb : partialNode path b = Done (mkPartialEnv (enter nb)
        (PositiveMap.map linearValue (match descend path (treeMasks b) with Some m => variables m | None => PositiveMap.empty Value end))
        (PositiveMap.empty N))) by (unfold partialNode; now rewrite Db).
      destruct (Pa _ _ Pna) as (KdA & WtA & _).
      destruct (Pb _ _ Pnb) as (KdB & WtB & _).
      split; [exact KdB|].
      apply layoutExtension_of_wellTyped; [exact WtB|].
      intro k. destruct k as [s|s]; [|cbn [lookup partialData enter]; rewrite PositiveMap.gempty; exact I].
      cbn [lookup partialData]. unfold enter at 1 2. cbn [own].
      destruct (PositiveMap.find (symbolKey s) (variables na)) as [v1|] eqn:V1; [|exact I].
      destruct (proj1 (WAB path na nb (symbolKey s) Da Db) v1 V1) as [v2 [V2 _]].
      rewrite V2.
      destruct (KdA (InstanceSlot s) v1 V1) as [decl [l [Td Sh]]].
      pose proof (WtA (InstanceSlot s) v1 decl l V1 Td Sh) as Cf1.
      pose proof (WtB (InstanceSlot s) v2 decl l V2 Td Sh) as Cf2.
      apply (valueLaneLe_of_conforms_observations l v1 v2 _ _ Cf1 Cf2).
      intros bit Bit Hm1.
      assert (Oa : laneObservation a path (symbolKey s) bit = Some (N.testbit (linearValue v1) bit)).
      { unfold laneObservation. rewrite Da, V1.
        rewrite linearWidth_eq_valueWidth. apply N.ltb_lt in Bit. rewrite Bit.
        unfold maskAt, maskEntry in Hm1. cbn [lookup partialData partialMasks] in Hm1.
        unfold enter in Hm1. cbn [own] in Hm1. rewrite V1 in Hm1.
        destruct (descend path (treeMasks a)) as [ma|] eqn:Ma.
        - unfold PositiveMap.map in Hm1. rewrite PositiveMap.gmapi in Hm1.
          destruct (PositiveMap.find (symbolKey s) (variables ma)) as [mv|] eqn:Mv;
            [cbn [option_map] in Hm1; now rewrite Hm1
            |cbn [option_map] in Hm1; unfold fullMask in Hm1; now rewrite Hm1].
        - cbn [variables emptyTree] in Hm1. rewrite PositiveMap.gempty in Hm1.
          unfold fullMask in Hm1. now rewrite Hm1. }
      pose proof (RAB path (symbolKey s) bit _ Oa) as Ob.
      unfold laneObservation in Ob. rewrite Db, V2 in Ob.
      destruct (N.ltb bit (linearWidth v2) && N.testbit _ bit) eqn:E; [|discriminate].
      apply andb_true_iff in E as [_ Hm2]. injection Ob as EqBit.
      split; [|symmetry; exact EqBit].
      unfold maskAt, maskEntry. cbn [lookup partialData partialMasks].
      unfold enter. cbn [own]. rewrite V2.
      destruct (descend path (treeMasks b)) as [mb|] eqn:Mb.
      + unfold PositiveMap.map. rewrite PositiveMap.gmapi.
        destruct (PositiveMap.find (symbolKey s) (variables mb)) as [mv|] eqn:Mv;
          [exact Hm2|unfold fullMask; rewrite <- linearWidth_eq_valueWidth; exact Hm2].
      + cbn [variables emptyTree]. rewrite PositiveMap.gempty.
        unfold fullMask. rewrite <- linearWidth_eq_valueWidth. exact Hm2.
    - exfalso. destruct (proj1 SkP (ex_intro _ na eq_refl)); discriminate.
    - exfalso. destruct (proj2 SkP (ex_intro _ nb eq_refl)); discriminate. }
  refine (conj Sk (conj _ (conj _ (conj P1 P2)))).
  - exact (ObsDir s1 s2 Sk W R12 P1 P2).
  - apply (ObsDir s2 s1).
    + intro p. symmetry. apply Sk.
    + intros p nb na k Db Da. destruct (W p na nb k Da Db) as [AB BA].
      split; [intros w Hw; destruct (BA w Hw) as [v [Hv Eq]]; exists v; auto|
              intros v Hv; destruct (AB v Hv) as [w [Hw Eq]]; exists w; auto].
    + exact R21.
    + exact P2.
    + exact P1.
Qed.

(* ---- 7. Zero-assumption Done-equivalence (no AllSymbolsShaped, no MasksBounded) ---- *)

From Cyclith.Check Require Import Access.
From Cyclith.Runtime.Core Require Import Persistence PatchFitsBase PatchFits.

Lemma valueBits_eq_valueWidth v : valueBits v = valueWidth v.
Proof.
  revert v. fix IH 1. intros [b|xs]; cbn; [reflexivity|].
  induction xs as [|x xs T]; cbn; [reflexivity|].
  now rewrite IH, T.
Qed.

Lemma canonicalize_valueWidth d owner s v :
  valueWidth (canonicalize d owner s v) = valueWidth v.
Proof.
  unfold canonicalize. destruct (flopsKeyb d owner s); [reflexivity|].
  rewrite <- !valueBits_eq_valueWidth. apply maskValue_size.
Qed.

Lemma persistentMask_high_of_shape d owner s decl l bit :
  table_lookup symbol_id_eq_dec s (symbol_table d) = Some decl ->
  shapeOf d (symbol_type decl) = Some l ->
  (sizeOf l <= bit)%N ->
  N.testbit (persistentMask d owner s) bit = false.
Proof.
  intros Td Sh Ge. unfold persistentMask.
  destruct (maskedFlopsKeyb d owner s); [|apply N.bits_0].
  destruct (writtenb (combWrittenMap d) s).
  - rewrite N.land_spec. unfold symbolFullMask. rewrite Td.
    unfold bitsIn. rewrite Sh. rewrite N.ones_spec_high by exact Ge.
    apply Bool.andb_false_r.
  - unfold symbolFullMask. rewrite Td. unfold bitsIn. rewrite Sh.
    apply N.ones_spec_high. exact Ge.
Qed.

Lemma maskValue_eq_of_valueLaneLe m v1 m1 v2 m2 :
  ValueLaneLe v1 m1 v2 m2 ->
  (forall bit, N.testbit m bit = true -> (bit < valueWidth v1)%N -> N.testbit m1 bit = true) ->
  Persistence.maskValue m v1 = Persistence.maskValue m v2.
Proof.
  revert m v1 m1 v2 m2. fix IH 2.
  intros m [x|xs] m1 [y|ys] m2 H Hm; cbn in H |- *; try contradiction.
  - destruct H as [W B]. destruct x as [wx vx], y as [wy vy]. cbn in W. subst wy.
    f_equal. apply (f_equal (Build_SzBits wx)). apply Zmod.unsigned_inj.
    rewrite !bits.unsigned_and, !bits.unsigned_of_Z.
    apply Z.bits_inj; intro i.
    destruct (Z_lt_ge_dec i 0) as [Neg|Ge].
    + now rewrite !Z.testbit_neg_r by exact Neg.
    + rewrite !Z.land_spec.
      destruct (Z_lt_ge_dec i (Z.pos wx)) as [Lt|Hi].
      * rewrite !Z.mod_pow2_bits_low by lia.
        rewrite !Z.testbit_of_N' by lia.
        destruct (N.testbit m (Z.to_N i)) eqn:Em;
          [|now rewrite !Bool.andb_false_r].
        rewrite !Bool.andb_true_r.
        pose proof (Hm (Z.to_N i) Em ltac:(cbn [valueWidth szWidth]; lia)) as Hm1.
        exact (proj2 (B i (conj (Z.ge_le _ _ Ge) Lt) Hm1)).
      * rewrite !Z.mod_pow2_bits_high by lia. now rewrite !Bool.andb_false_r.
  - f_equal.
    assert (Go : forall as1 as2 off k,
      (fix go (as1 as2 : list Value) (off : N) : Prop :=
        match as1, as2 with
        | [], [] => True
        | a :: t1, b :: t2 =>
            ValueLaneLe a (N.shiftr m1 off) b (N.shiftr m2 off) /\
            go t1 t2 (off + valueWidth a)%N
        | _, _ => False
        end) as1 as2 off ->
      (forall bit, N.testbit k bit = true ->
        (bit < fold_right (fun v n => (valueWidth v + n)%N) 0%N as1)%N ->
        N.testbit (N.shiftr m1 off) bit = true) ->
      (fix go ys k := match ys with [] => []
        | x :: tail => Persistence.maskValue k x :: go tail (N.shiftr k (valueBits x)) end) as1 k =
      (fix go ys k := match ys with [] => []
        | x :: tail => Persistence.maskValue k x :: go tail (N.shiftr k (valueBits x)) end) as2 k).
    { induction as1 as [|a t1 T]; intros [|b t2] off k P Hk;
        cbn in P |- *; try contradiction; auto.
      destruct P as [AB Pt].
      f_equal.
      - apply (IH k a (N.shiftr m1 off) b (N.shiftr m2 off) AB).
        intros bit Hb Lt. apply Hk; [exact Hb|cbn [fold_right]; lia].
      - rewrite valueBits_eq_valueWidth.
        rewrite (valueBits_eq_valueWidth b), <- (valueLaneLe_width _ _ _ _ AB).
        apply (T t2 (off + valueWidth a)%N (N.shiftr k (valueWidth a)) Pt).
        intros bit Hb Lt.
        rewrite N.shiftr_spec' in Hb |- *.
        pose proof (Hk (bit + valueWidth a)%N Hb ltac:(cbn [fold_right]; lia)) as H1.
        rewrite N.shiftr_spec' in H1.
        now replace (bit + (off + valueWidth a))%N with (bit + valueWidth a + off)%N by lia. }
    apply (Go xs ys 0%N m H).
    intros bit Hb Lt. rewrite N.shiftr_0_r. exact (Hm bit Hb Lt).
Qed.

Lemma canonicalize_eq_of_valueLaneLe d owner s v1 m1 v2 m2 :
  ValueLaneLe v1 m1 v2 m2 ->
  (forall bit, N.testbit (persistentMask d owner s) bit = true ->
    (bit < valueWidth v1)%N -> N.testbit m1 bit = true) ->
  (flopsKeyb d owner s = true ->
    fullyKnown (mkPartialValue v1 m1) = true) ->
  canonicalize d owner s v1 = canonicalize d owner s v2.
Proof.
  intros H Hm Hf. unfold canonicalize.
  destruct (flopsKeyb d owner s) eqn:Pure.
  - exact (proj2 (valueLaneLe_fullyKnown _ _ _ _ H (Hf eq_refl))).
  - exact (maskValue_eq_of_valueLaneLe _ _ _ _ _ H Hm).
Qed.

Lemma commitWrites_layout_done d e1 e2 ws after1 :
  LayoutExtension d e1 e2 ->
  commitWrites d e1 ws = Done after1 ->
  exists after2, commitWrites d e2 ws = Done after2 /\ LayoutExtension d after1 after2.
Proof.
  revert e1 e2. induction ws as [|[a v] ws IH]; intros e1 e2 L C; cbn [commitWrites] in C |- *.
  - injection C as <-. exists e2. auto.
  - destruct (store d e1 a v) as [m1| | | |] eqn:S1; cbn [next] in C; try discriminate.
    destruct (layoutExtension_store d e1 e2 a v L m1 S1) as [m2 [S2 Lm]].
    rewrite S2. cbn [next]. exact (IH m1 m2 Lm C).
Qed.

Lemma edgeLocal_obs_done_dir d bs fs j h u :
  PartialEnvObsEq d (partialEnter bs) (partialEnter fs) ->
  edgeLocal d j h bs = Done u ->
  edgeLocal d j h fs = Done u.
Proof.
  intros Eq Run.
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Eq)))))) as L12.
  pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Eq)))))) as L21.
  unfold PartialEnvObsEq in Eq.
  destruct Eq as (_ & _ & _ & _ & _ & _ & Ext12 & Ext21).
  assert (Ctx12 : ContextualStorageLe d (partialEnter bs) (partialEnter fs))
    by exact (layoutExtension_contextual d _ _ Ext12).
  unfold edgeLocal, edgeLocalWith in Run |- *.
  apply next_done in Run as [effects [Agg Replay]].
  assert (Agg2 : aggregate (map (isolatedEdge d h (partialEnter fs)) (localEdges d j)) = Done effects).
  { assert (Go : forall ps ef,
      aggregate (map (isolatedEdge d h (partialEnter bs)) ps) = Done ef ->
      aggregate (map (isolatedEdge d h (partialEnter fs)) ps) = Done ef).
    { induction ps as [|p ps IH]; intros ef A; cbn in A |- *; [exact A|].
      destruct (isolatedEdge d h (partialEnter bs) p) as [e0| | | |] eqn:E;
      destruct (aggregate (map (isolatedEdge d h (partialEnter bs)) ps)) as [efs| | | |] eqn:T;
        cbn in A; try discriminate.
      injection A as <-.
      unfold isolatedEdge in E.
      apply next_done in E as [[[after b] n] [Act EqE]]. injection EqE as <-.
      destruct (checked_activation_growth d h p _ _ after b n Ctx12 Act) as [a' [B _]].
      assert (Ep : isolatedEdge d h (partialEnter fs) p = Done (b, n)) by (unfold isolatedEdge; now rewrite B).
      rewrite Ep, (IH efs eq_refl). reflexivity. }
    exact (Go _ _ Agg). }
  rewrite Agg2. cbn [next].
  apply next_done in Replay as [after1 [Rep Proj]].
  unfold replayEffects in Rep |- *.
  apply next_done in Rep as [ign [Disj Rep]].
  rewrite Disj. cbn [next].
  apply next_done in Rep as [blk1 [Blk Nba]].
  rewrite replayBlocking_concat in Blk |- *.
  rewrite replayNBA_concat in Nba.
  destruct (commitWrites_layout_done d _ _ _ blk1 Ext12 Blk) as [blk2 [Blk2 Lblk12]].
  destruct (commitWrites_layout_done d _ _ _ blk2 Ext21 Blk2) as [blk1' [Blk1' Lblk21]].
  rewrite Blk in Blk1'. injection Blk1' as <-.
  rewrite Blk2. cbn [next].
  rewrite replayNBA_concat.
  assert (Lf12 : LayoutExtension d (freshPartial blk1) (freshPartial blk2))
    by exact (layoutExtension_fresh d _ _ Lblk12).
  assert (Lf21 : LayoutExtension d (freshPartial blk2) (freshPartial blk1))
    by exact (layoutExtension_fresh d _ _ Lblk21).
  destruct (commitWrites_layout_done d _ _ _ after1 Lf12 Nba) as [after2 [Nba2 La12]].
  destruct (commitWrites_layout_done d _ _ _ after2 Lf21 Nba2) as [after1' [Nba1' La21]].
  rewrite Nba in Nba1'. injection Nba1' as <-.
  rewrite Nba2. cbn [next].
  unfold projectPersistent in Proj |- *.
  apply next_done in Proj as [vs [Rows Chk]].
  destruct (localCanonicalCheck d j (Node vs (PositiveMap.empty HMap))) eqn:Lc; [|discriminate].
  injection Chk as <-.
  assert (RowsEq : forall rows vs0,
    NoDup (map fst rows) ->
    (forall k v, PositiveMap.find k vs0 = Some v ->
      exists decl l, table_lookup symbol_id_eq_dec (symbolOfKey k) (symbol_table d) = Some decl /\
        shapeOf d (symbol_type decl) = Some l /\ conforms l v = true) ->
    (forall k v1, In (k, v1) rows ->
      lookup (partialData after1) (InstanceSlot (symbolOfKey k)) = Some v1) ->
    projectPersistentRows d j after1 rows = Done vs0 ->
    projectPersistentRows d j after2
      (map (fun kv => (fst kv,
        match lookup (partialData after2) (InstanceSlot (symbolOfKey (fst kv))) with
        | Some v2 => v2 | None => snd kv end)) rows) = Done vs0).
  { induction rows as [|[k v1] rest IH]; intros vs0 Nd Wt InR R0;
      cbn [map projectPersistentRows] in R0 |- *; [exact R0|].
    inversion Nd as [|? ? Fresh Nd']; subst.
    destruct (projectPersistentRows d j after1 rest) as [tail| | | |] eqn:Tr;
      cbn [next] in R0; try discriminate.
    assert (NotIn : PositiveMap.find k tail = None).
    { destruct (PositiveMap.find k tail) as [w|] eqn:Fw; [|reflexivity].
      exfalso. clear -Tr Fw Fresh. revert tail Fw Tr.
      induction rest as [|[k0 v0] r IHr]; intros tail Fw Tr; cbn [projectPersistentRows] in Tr.
      - injection Tr as <-. rewrite PositiveMap.gempty in Fw. discriminate.
      - destruct (projectPersistentRows d j after1 r) as [t0| | | |] eqn:T0;
          cbn [next] in Tr; try discriminate.
        destruct (maskedFlopsKeyb d j (symbolOfKey k0)).
        + destruct (N.eqb _ _); [|discriminate].
          injection Tr as <-.
          assert (Ne : k <> k0) by (intro E; subst; apply Fresh; left; reflexivity).
          rewrite PositiveMap.gso in Fw by exact Ne.
          apply (IHr ltac:(intro Hin; apply Fresh; now right) t0 Fw eq_refl).
        + injection Tr as <-. apply (IHr ltac:(intro Hin; apply Fresh; now right) t0 Fw eq_refl). }
    assert (In1 : lookup (partialData after1) (InstanceSlot (symbolOfKey k)) = Some v1)
      by (apply InR; now left).
    pose proof (La12 (InstanceSlot (symbolOfKey k))) as S12.
    pose proof (La21 (InstanceSlot (symbolOfKey k))) as S21.
    unfold SlotExtension in S12, S21. rewrite In1 in S12, S21.
    destruct (lookup (partialData after2) (InstanceSlot (symbolOfKey k))) as [v2|] eqn:In2;
      [|contradiction].
    destruct (maskedFlopsKeyb d j (symbolOfKey k)) eqn:Fk.
    - destruct (N.eqb (N.land (maskAt after1 (InstanceSlot (symbolOfKey k))) (persistentMask d j (symbolOfKey k)))
                (persistentMask d j (symbolOfKey k))) eqn:Req1; [|discriminate].
      injection R0 as <-.
      assert (WtT : forall k0 v0, PositiveMap.find k0 tail = Some v0 ->
        exists decl l, table_lookup symbol_id_eq_dec (symbolOfKey k0) (symbol_table d) = Some decl /\
          shapeOf d (symbol_type decl) = Some l /\ conforms l v0 = true).
      { intros k0 v0 F0. destruct (Pos.eq_dec k k0) as [->|Ne]; [congruence|].
        apply (Wt k0 v0). rewrite PositiveMap.gso by congruence. exact F0. }
      cbn [fst snd]. rewrite In2. cbn [projectPersistentRows].
      rewrite (IH tail Nd' WtT (fun k0 v0 H => InR k0 v0 (or_intror H)) eq_refl). cbn [next].
      rewrite Fk.
      destruct (Wt k (canonicalize d j (symbolOfKey k) v1) (PositiveMap.gss _ _ _))
        as [decl [l [Td [Sh Cf]]]].
      assert (W1 : valueWidth v1 = sizeOf l).
      { rewrite <- (canonicalize_valueWidth d j (symbolOfKey k) v1).
        rewrite <- linearWidth_eq_valueWidth. exact (linearWidth_conforms l _ Cf). }
      assert (MaskSub : forall bit, N.testbit (persistentMask d j (symbolOfKey k)) bit = true ->
        (bit < valueWidth v1)%N /\
        N.testbit (maskAt after1 (InstanceSlot (symbolOfKey k))) bit = true /\
        N.testbit (maskAt after2 (InstanceSlot (symbolOfKey k))) bit = true).
      { intros bit Hb.
        assert (Lt : (bit < valueWidth v1)%N).
        { destruct (N.lt_ge_cases bit (valueWidth v1)) as [Lt|Ge]; [exact Lt|].
          rewrite W1 in Ge. rewrite (persistentMask_high_of_shape d j (symbolOfKey k) decl l bit Td Sh Ge) in Hb.
          discriminate. }
        apply N.eqb_eq in Req1.
        assert (H1 : N.testbit (maskAt after1 (InstanceSlot (symbolOfKey k))) bit = true).
        { rewrite <- Req1 in Hb. rewrite N.land_spec in Hb.
          exact (proj1 (proj1 (andb_true_iff _ _) Hb)). }
        assert (H2 : N.testbit (maskAt after2 (InstanceSlot (symbolOfKey k))) bit = true).
        { rewrite <- (valueLaneLe_mask_agree _ _ _ _ S12 S21 bit Lt). exact H1. }
        exact (conj Lt (conj H1 H2)). }
      assert (Req2 : N.eqb (N.land (maskAt after2 (InstanceSlot (symbolOfKey k))) (persistentMask d j (symbolOfKey k)))
                (persistentMask d j (symbolOfKey k)) = true).
      { apply N.eqb_eq, N.bits_inj; intro bit. rewrite N.land_spec.
        destruct (N.testbit (persistentMask d j (symbolOfKey k)) bit) eqn:Hb;
          [|now rewrite Bool.andb_false_r].
        rewrite Bool.andb_true_r. exact (proj2 (proj2 (MaskSub bit Hb))). }
      rewrite Req2. f_equal. f_equal. symmetry.
      apply (canonicalize_eq_of_valueLaneLe d j (symbolOfKey k) v1 _ v2 _ S12).
      + intros bit Hb _. exact (proj1 (proj2 (MaskSub bit Hb))).
      + intro Pure. unfold fullyKnown. apply N.eqb_eq, coversWidth_iff.
        intros bit Bit.
        assert (Hb : N.testbit (persistentMask d j (symbolOfKey k)) bit = true).
        { rewrite (persistentMask_pure d j (symbolOfKey k) Pure).
          unfold symbolFullMask. rewrite Td. unfold bitsIn. rewrite Sh.
          apply N.ones_spec_low. rewrite <- W1. exact Bit. }
        exact (proj1 (proj2 (MaskSub bit Hb))).
    - injection R0 as <-.
      cbn [fst snd]. rewrite In2. cbn [projectPersistentRows].
      rewrite (IH tail Nd' Wt (fun k0 v0 H => InR k0 v0 (or_intror H)) eq_refl). cbn [next].
      now rewrite Fk. }
  assert (MapEq : map (fun kv => (fst kv,
      match lookup (partialData after2) (InstanceSlot (symbolOfKey (fst kv))) with
      | Some v2 => v2 | None => snd kv end)) (PositiveMap.elements (own (partialData after1))) =
    PositiveMap.elements (own (partialData after2))).
  { apply sorted_eq_of_InA with (lt := PositiveMap.E.lt).
    - exact (fun x H => PositiveMap.E.lt_not_eq x x H eq_refl).
    - exact (fun x y z => PositiveMap.E.lt_trans x y z).
    - pose proof (PositiveMap.elements_3 (own (partialData after1))) as S1.
      clear -S1. induction S1; [constructor|].
      constructor; [exact IHS1|].
      destruct l; [constructor|]. inversion H; subst. constructor. exact H1.
    - exact (PositiveMap.elements_3 (own (partialData after2))).
    - intros [k v]. split; intro Hin.
      + apply in_map_iff in Hin as [[k0 v1] [Eqp I1]]. cbn in Eqp. injection Eqp as -> <-.
        apply PositiveMap.elements_complete in I1.
        assert (In1 : lookup (partialData after1) (InstanceSlot (symbolOfKey k)) = Some v1).
        { cbn [lookup partialData]. now rewrite (symbolKey_symbolOfKey k). }
        pose proof (La12 (InstanceSlot (symbolOfKey k))) as S12.
        unfold SlotExtension in S12. rewrite In1 in S12.
        destruct (lookup (partialData after2) (InstanceSlot (symbolOfKey k))) as [v2|] eqn:In2;
          [|contradiction].
        apply PositiveMap.elements_correct.
        assert (Kk : N.succ_pos (Pos.pred_N k) = k) by exact (symbolKey_symbolOfKey k).
        cbn [lookup partialData] in In2 |- *. rewrite Kk.
        destruct (PositiveMap.find k (own (partialData after2))) as [w|] eqn:F2;
          [reflexivity|unfold symbolOfKey in In2; cbn [symbolKey] in In2; rewrite Kk in In2; congruence].
      + apply PositiveMap.elements_complete in Hin.
        assert (In2 : lookup (partialData after2) (InstanceSlot (symbolOfKey k)) = Some v).
        { cbn [lookup partialData]. now rewrite (symbolKey_symbolOfKey k). }
        pose proof (La21 (InstanceSlot (symbolOfKey k))) as S21.
        unfold SlotExtension in S21. rewrite In2 in S21.
        destruct (lookup (partialData after1) (InstanceSlot (symbolOfKey k))) as [v1|] eqn:In1;
          [|contradiction].
        apply in_map_iff. exists (k, v1). split; [cbn [fst snd]; rewrite In2; reflexivity|].
        apply PositiveMap.elements_correct.
        cbn [lookup partialData] in In1. now rewrite (symbolKey_symbolOfKey k) in In1. }
  assert (Nd1 : NoDup (map fst (PositiveMap.elements (own (partialData after1))))).
  { pose proof (PositiveMap.elements_3w (own (partialData after1))) as Nd.
    clear -Nd. induction Nd; [constructor|].
    constructor; [|exact IHNd].
    intro Hin. apply in_map_iff in Hin as [[j0 w0] [E Iw]]. cbn in E. subst j0.
    apply H. apply InA_alt. exists (fst x, w0). split; [reflexivity|exact Iw]. }
  assert (WtVs : forall k v, PositiveMap.find k vs = Some v ->
    exists decl l, table_lookup symbol_id_eq_dec (symbolOfKey k) (symbol_table d) = Some decl /\
      shapeOf d (symbol_type decl) = Some l /\ conforms l v = true).
  { intros k v Fv.
    unfold localCanonicalCheck in Lc. apply andb_true_iff in Lc as [Lc _].
    unfold localCheck in Lc. rewrite forallb_forall in Lc.
    specialize (Lc (k, v) (PositiveMap.elements_correct vs k Fv)).
    cbn [fst snd variables] in Lc.
    apply andb_true_iff in Lc as [_ Lc].
    destruct (table_lookup symbol_id_eq_dec (symbolOfKey k) (symbol_table d)) as [decl|] eqn:Td; [|discriminate].
    destruct (layoutOf d (List.length (type_table d)) (symbol_type decl)) as [l|] eqn:Lo; [|discriminate].
    exists decl, l. exact (conj eq_refl (conj Lo Lc)). }
  assert (InR1 : forall k v1, In (k, v1) (PositiveMap.elements (own (partialData after1))) ->
    lookup (partialData after1) (InstanceSlot (symbolOfKey k)) = Some v1).
  { intros k v1 Hin. apply PositiveMap.elements_complete in Hin.
    cbn [lookup partialData]. now rewrite (symbolKey_symbolOfKey k). }
  rewrite <- MapEq.
  rewrite (RowsEq (PositiveMap.elements (own (partialData after1))) vs Nd1 WtVs InR1 Rows).
  cbn [next]. now rewrite Lc.
Qed.

Lemma edgeLocal_obs_done d bs fs :
  PartialEnvObsEq d (partialEnter bs) (partialEnter fs) ->
  forall j h u, edgeLocal d j h bs = Done u <-> edgeLocal d j h fs = Done u.
Proof.
  intros Eq j h u. split.
  - exact (edgeLocal_obs_done_dir d bs fs j h u Eq).
  - apply (edgeLocal_obs_done_dir d fs bs j h u).
    destruct Eq as (Kd1 & Wt1 & C1 & Kd2 & Wt2 & C2 & L12 & L21).
    exact (conj Kd2 (conj Wt2 (conj C2 (conj Kd1 (conj Wt1 (conj C1 (conj L21 L12))))))).
Qed.

Lemma edgeTree_obs_done d cs fs :
  PartialTreeObsEq d cs fs ->
  forall fuel h j u,
    edgeTree d (fun _ => None) fuel h j cs = Done u <->
    edgeTree d (fun _ => None) fuel h j fs = Done u.
Proof.
  intros Obs fuel. revert cs fs Obs.
  assert (Dir : forall n a b h j u,
    PartialTreeObsEq d a b ->
    edgeTree d (fun _ => None) n h j a = Done u ->
    edgeTree d (fun _ => None) n h j b = Done u).
  { induction n as [|n IH]; intros a b h j u Obs Run; cbn [edgeTree] in Run |- *;
      [discriminate|].
    destruct (entry d j) as [e|]; [|discriminate].
    apply next_done in Run as [xs [Agg DoneU]].
    cbn [aggregate] in Agg |- *.
    destruct (edgeLocal d j h a) as [here| | | |] eqn:La;
    destruct (aggregate (map (fun j0 => take snapshot <- partialChild a j0;
      take update <- edgeTree d (fun _ => None) n h j0 snapshot; Done (j0, update))
      (selected_children e))) as [rest| | | |] eqn:AggR;
      cbn [next failure joinFailure] in Agg; try discriminate.
    injection Agg as <-. injection DoneU as <-.
    assert (Lb : edgeLocal d j h b = Done here).
    { apply (edgeLocal_obs_done d a b (partialEnvObsEq_at_path d a b [] a b Obs eq_refl eq_refl eq_refl eq_refl)).
      exact La. }
    rewrite Lb.
    assert (AggB : aggregate (map (fun k => take snapshot <- partialChild b k;
      take update <- edgeTree d (fun _ => None) n h k snapshot; Done (k, update))
      (selected_children e)) = Done rest).
    { revert rest AggR.
      induction (selected_children e) as [|k ks IHk]; intros rest0 Ar; cbn in Ar |- *; [exact Ar|].
      destruct (take snapshot <- partialChild a k;
        take update <- edgeTree d (fun _ => None) n h k snapshot; Done (k, update)) as [q| | | |] eqn:Aq;
      destruct (aggregate (map (fun j0 => take snapshot <- partialChild a j0;
        take update <- edgeTree d (fun _ => None) n h j0 snapshot; Done (j0, update)) ks)) as [qs| | | |] eqn:Aqs;
        cbn [next failure joinFailure] in Ar; try discriminate.
      injection Ar as <-.
      apply next_done in Aq as [sa [Ca Aq]].
      apply next_done in Aq as [ua [Ea Eqq]]. injection Eqq as <-.
      pose proof (proj1 Obs [k]) as Sk. unfold pathExists in Sk. cbn [descend] in Sk.
      unfold partialChild in Ca.
      destruct (HMap.child (treeData a) k) as [da|] eqn:Da; cbn [fetch next] in Ca; [|discriminate].
      injection Ca as <-.
      destruct (HMap.child (treeData b) k) as [db|] eqn:Db.
      - pose proof (partialTreeObsEq_child d a b k _ _ Obs
          ltac:(unfold partialChild; now rewrite Da)
          ltac:(unfold partialChild; now rewrite Db)) as Sub.
        assert (Eb : (take snapshot <- partialChild b k;
          take update <- edgeTree d (fun _ => None) n h k snapshot; Done (k, update)) = Done (k, ua)).
        { unfold partialChild. rewrite Db. cbn [fetch next]. rewrite (IH _ _ h k ua Sub Ea). reflexivity. }
        rewrite Eb, (IHk qs eq_refl). reflexivity.
      - exfalso. destruct (proj1 Sk (ex_intro _ da eq_refl)); discriminate. }
    rewrite AggB. reflexivity. }
  intros cs fs Obs h j u. split.
  - exact (Dir fuel cs fs h j u Obs).
  - apply (Dir fuel fs cs h j u).
    destruct Obs as (Sk & E12 & E21 & P1 & P2).
    exact (conj (fun p => iff_sym (Sk p)) (conj E21 (conj E12 (conj P2 P1)))).
Qed.
