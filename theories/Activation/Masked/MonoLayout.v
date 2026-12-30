From Stdlib Require Import List Bool FMapPositive Lia NArith ZArith.
Require Export Cyclith.Activation.Masked.MonoActivation.
Require Import Cyclith.Activation.Masked.StorageLaws.
Require Import Cyclith.Activation.Masked.LaneLaws.
Require Import Cyclith.Activation.Proofs.StorageLaws.
Require Import Cyclith.Activation.Proofs.RegionLaws.
Require Import Cyclith.Activation.Proofs.Operands.
Import ListNotations.

(* Recursive lane-wise information order on conforming values.
   Offsets follow declaration order, matching canonicalValue and pathOffset. *)
Fixpoint ValueLaneLe (v1 : Value) (m1 : N) (v2 : Value) (m2 : N) : Prop :=
  match v1, v2 with
  | VBits x, VBits y =>
      szWidth x = szWidth y /\
      forall i, (0 <= i < Z.pos (szWidth x))%Z ->
        N.testbit m1 (Z.to_N i) = true ->
        N.testbit m2 (Z.to_N i) = true /\ lane (szValue x) i = lane (szValue y) i
  | VArray xs, VArray ys =>
      (fix go (as1 as2 : list Value) (off : N) : Prop :=
        match as1, as2 with
        | [], [] => True
        | a :: t1, b :: t2 =>
            ValueLaneLe a (N.shiftr m1 off) b (N.shiftr m2 off) /\
            go t1 t2 (off + valueWidth a)%N
        | _, _ => False
        end) xs ys 0%N
  | _, _ => False
  end.

Lemma valueLaneLe_width v1 m1 v2 m2 :
  ValueLaneLe v1 m1 v2 m2 -> valueWidth v1 = valueWidth v2.
Proof.
  revert v1 m1 v2 m2. fix IH 1. intros [x|xs] m1 [y|ys] m2 H; cbn in H; try contradiction.
  - destruct H as [W _]. cbn. now rewrite W.
  - cbn [valueWidth].
    assert (G : forall as1 as2 off,
      (fix go (as1 as2 : list Value) (off : N) : Prop :=
        match as1, as2 with
        | [], [] => True
        | a :: t1, b :: t2 =>
            ValueLaneLe a (N.shiftr m1 off) b (N.shiftr m2 off) /\
            go t1 t2 (off + valueWidth a)%N
        | _, _ => False
        end) as1 as2 off ->
      fold_right (fun v n => (valueWidth v + n)%N) 0%N as1 =
      fold_right (fun v n => (valueWidth v + n)%N) 0%N as2).
    { induction as1 as [|a t1 T]; intros [|b t2] off P; cbn in P; try contradiction; auto.
      destruct P as [A B]. cbn. rewrite (IH _ _ _ _ A), (T _ _ B). reflexivity. }
    exact (G xs ys 0%N H).
Qed.

Lemma valueLaneLe_mask_ext v1 m1 v2 m2 n1 n2 :
  (forall k, (k < valueWidth v1)%N ->
    N.testbit m1 k = N.testbit n1 k /\ N.testbit m2 k = N.testbit n2 k) ->
  ValueLaneLe v1 m1 v2 m2 -> ValueLaneLe v1 n1 v2 n2.
Proof.
  revert v1 m1 v2 m2 n1 n2. fix IH 1.
  intros [x|xs] m1 [y|ys] m2 n1 n2 E H; cbn in H |- *; try contradiction.
  - destruct H as [W B]. split; [exact W|]. intros i I Hi.
    specialize (E (Z.to_N i) ltac:(cbn; lia)). destruct E as [E1 E2].
    rewrite <- E1 in Hi. destruct (B i I Hi) as [M L].
    rewrite E2 in M. auto.
  - assert (G : forall as1 as2 off,
      (forall k, (k < fold_right (fun v n => (valueWidth v + n)%N) 0%N as1)%N ->
        N.testbit (N.shiftr m1 off) k = N.testbit (N.shiftr n1 off) k /\
        N.testbit (N.shiftr m2 off) k = N.testbit (N.shiftr n2 off) k) ->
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
            ValueLaneLe a (N.shiftr n1 off) b (N.shiftr n2 off) /\
            go t1 t2 (off + valueWidth a)%N
        | _, _ => False
        end) as1 as2 off).
    { induction as1 as [|a t1 T]; intros [|b t2] off F P; cbn in P |- *; try contradiction; auto.
      destruct P as [A B]. split.
      - eapply IH; [|exact A]. intros k K. apply F. cbn. lia.
      - apply T; [|exact B]. intros k K.
        rewrite !N.shiftr_spec'. specialize (F (valueWidth a + k)%N ltac:(cbn; lia)).
        rewrite !N.shiftr_spec' in F.
        replace (k + (off + valueWidth a))%N with (valueWidth a + k + off)%N by lia.
        exact F. }
    apply G; [|exact H]. intros k K. rewrite !N.shiftr_0_r. apply E. exact K.
Qed.

Lemma valueLaneLe_refl v m : ValueLaneLe v m v m.
Proof.
  revert v m. fix IH 1. intros [x|xs] m; cbn.
  - split; [reflexivity|]. intros i _ H. auto.
  - assert (G : forall ys off,
      (fix go (as1 as2 : list Value) (off : N) : Prop :=
        match as1, as2 with
        | [], [] => True
        | a :: t1, b :: t2 =>
            ValueLaneLe a (N.shiftr m off) b (N.shiftr m off) /\
            go t1 t2 (off + valueWidth a)%N
        | _, _ => False
        end) ys ys off).
    { induction ys as [|a t T]; intro off; cbn; [exact I|split; [apply IH|apply T]]. }
    apply G.
Qed.

Lemma valueLaneLe_trans v1 m1 v2 m2 v3 m3 :
  ValueLaneLe v1 m1 v2 m2 -> ValueLaneLe v2 m2 v3 m3 -> ValueLaneLe v1 m1 v3 m3.
Proof.
  revert v1 m1 v2 m2 v3 m3. fix IH 1.
  intros [x|xs] m1 [y|ys] m2 [z|zs] m3 H K; cbn in H, K |- *; try contradiction.
  - destruct H as [W1 B1], K as [W2 B2]. split; [congruence|].
    intros i I Hi. destruct (B1 i I Hi) as [M2 L12].
    destruct (B2 i ltac:(lia) M2) as [M3 L23]. split; [exact M3|congruence].
  - assert (G : forall as1 as2 as3 off,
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
            ValueLaneLe a (N.shiftr m2 off) b (N.shiftr m3 off) /\
            go t1 t2 (off + valueWidth a)%N
        | _, _ => False
        end) as2 as3 off ->
      (fix go (as1 as2 : list Value) (off : N) : Prop :=
        match as1, as2 with
        | [], [] => True
        | a :: t1, b :: t2 =>
            ValueLaneLe a (N.shiftr m1 off) b (N.shiftr m3 off) /\
            go t1 t2 (off + valueWidth a)%N
        | _, _ => False
        end) as1 as3 off).
    { induction as1 as [|a t1 T]; intros [|b t2] [|c t3] off P Q; cbn in P, Q |- *;
        try contradiction; auto.
      destruct P as [AB Pt], Q as [BC Qt].
      pose proof (valueLaneLe_width _ _ _ _ AB) as Wa.
      rewrite <- Wa in Qt. split; [eapply IH; eassumption|eapply T; eassumption]. }
    exact (G xs ys zs 0%N H K).
Qed.

Lemma valueLaneLe_conforms l v1 m1 v2 m2 :
  conforms l v1 = true -> ValueLaneLe v1 m1 v2 m2 -> conforms l v2 = true.
Proof.
  revert v1 m1 v2 m2. induction l as [p|r el IH];
    intros [x|xs] m1 [y|ys] m2 C H; cbn in C, H |- *; try discriminate; try contradiction.
  - destruct H as [W _]. now rewrite <- W.
  - apply andb_true_iff in C as [Len All]. apply N.eqb_eq in Len.
    assert (G : forall as1 as2 off,
      forallb (conforms el) as1 = true ->
      (fix go (as1 as2 : list Value) (off : N) : Prop :=
        match as1, as2 with
        | [], [] => True
        | a :: t1, b :: t2 =>
            ValueLaneLe a (N.shiftr m1 off) b (N.shiftr m2 off) /\
            go t1 t2 (off + valueWidth a)%N
        | _, _ => False
        end) as1 as2 off ->
      List.length as2 = List.length as1 /\ forallb (conforms el) as2 = true).
    { induction as1 as [|a t1 T]; intros [|b t2] off F P; cbn in F, P |- *; try contradiction; auto.
      apply andb_true_iff in F as [Fa Ft]. destruct P as [AB Pt].
      destruct (T t2 (off + valueWidth a)%N Ft Pt) as [L2 F2].
      split; [cbn; congruence|]. now rewrite (IH _ _ _ _ Fa AB), F2. }
    destruct (G xs ys 0%N All H) as [L2 F2].
    rewrite L2, Len, N.eqb_refl, F2. reflexivity.
Qed.

Lemma valueLaneLe_zero l v m :
  conforms l v = true -> ValueLaneLe (zeroValue l) 0%N v m.
Proof.
  revert v m. induction l as [p|r el IH]; intros [x|xs] m C;
    cbn [zeroValue conforms ValueLaneLe] in C |- *; try discriminate.
  - apply Pos.eqb_eq in C. split; [symmetry; exact C|]. intros i _ H.
    rewrite N.bits_0 in H. discriminate.
  - apply andb_true_iff in C as [Len All]. apply N.eqb_eq in Len.
    assert (G : forall n ys off,
      N.of_nat (List.length ys) = N.of_nat n ->
      forallb (conforms el) ys = true ->
      (fix go (as1 as2 : list Value) (off : N) : Prop :=
        match as1, as2 with
        | [], [] => True
        | a :: t1, b :: t2 =>
            ValueLaneLe a (N.shiftr 0%N off) b (N.shiftr m off) /\
            go t1 t2 (off + valueWidth a)%N
        | _, _ => False
        end) (repeat (zeroValue el) n) ys off).
    { induction n as [|n T]; intros [|y ys] off L F; cbn in L, F |- *;
        try lia; try exact I.
      apply andb_true_iff in F as [Fy Ft]. split.
      - rewrite N.shiftr_0_l. now apply IH.
      - apply T; [lia|exact Ft]. }
    apply G; [lia|exact All].
Qed.

Lemma valueLaneLe_canonical v1 m1 v2 m2 :
  ValueLaneLe v1 m1 v2 m2 ->
  ValueLaneLe (canonicalValue v1 m1) m1 (canonicalValue v2 m2) m2.
Proof.
  revert v1 m1 v2 m2. fix IH 1.
  intros [x|xs] m1 [y|ys] m2 H; cbn in H |- *; try contradiction.
  - destruct H as [W B]. split; [exact W|]. intros i I Hi.
    destruct (B i I Hi) as [M2 L]. split; [exact M2|].
    unfold lane; cbn [szValue]. rewrite !bits.unsigned_of_Z.
    rewrite !Z.mod_pow2_bits_low by lia.
    rewrite !Z.land_spec, !Z.testbit_of_N' by lia.
    rewrite Hi, M2, !Bool.andb_true_r. exact L.
  - assert (G : forall as1 as2 off,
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
            ValueLaneLe a (N.shiftr m1 off) b (N.shiftr m2 off) /\
            go t1 t2 (off + valueWidth a)%N
        | _, _ => False
        end)
        ((fix go ys offset := match ys with
          | [] => [] | x::rest => canonicalValue x (N.shiftr m1 offset) :: go rest (offset + valueWidth x)%N end) as1 off)
        ((fix go ys offset := match ys with
          | [] => [] | x::rest => canonicalValue x (N.shiftr m2 offset) :: go rest (offset + valueWidth x)%N end) as2 off) off).
    { induction as1 as [|a t1 T]; intros [|b t2] off P; cbn in P |- *; try contradiction; auto.
      destruct P as [AB Pt]. split; [apply IH; exact AB|].
      rewrite canonicalValue_width, <- (valueLaneLe_width _ _ _ _ AB). apply T. exact Pt. }
    exact (G xs ys 0%N H).
Qed.

Lemma valueLaneLe_fullyKnown v1 m1 v2 m2 :
  ValueLaneLe v1 m1 v2 m2 ->
  fullyKnown (mkPartialValue v1 m1) = true ->
  fullyKnown (mkPartialValue v2 m2) = true /\ v1 = v2.
Proof.
  revert v1 m1 v2 m2. fix IH 1.
  intros [x|xs] m1 [y|ys] m2 H K; cbn in H; try contradiction.
  - destruct H as [W B]. unfold fullyKnown in K |- *.
    cbn [partialPayload knownMask fullMask valueWidth] in K |- *.
    apply N.eqb_eq, coversWidth_iff in K.
    assert (K2 : CoversWidth m2 (N.pos (szWidth y))).
    { intros i I. rewrite <- W in I. pose proof (B (Z.of_N i) ltac:(lia)) as H1.
      rewrite N2Z.id in H1. exact (proj1 (H1 (K i I))). }
    split; [apply N.eqb_eq, coversWidth_iff; exact K2|].
    f_equal. destruct x as [wx vx], y as [wy vy]. cbn in W. subst wy. f_equal.
    apply Zmod.unsigned_inj. apply Z.bits_inj; intro i.
    destruct (Z_lt_ge_dec i 0) as [L|L].
    + now rewrite !Z.testbit_neg_r by exact L.
    + destruct (Z_lt_ge_dec i (Z.pos wx)) as [Hi|Hi].
      * pose proof (B i ltac:(cbn; lia) (K (Z.to_N i) ltac:(cbn; lia))) as [_ Eq].
        exact Eq.
      * assert (A1 : Z.testbit (Zmod.unsigned vx) i = false).
        { pose proof (bits.unsigned_range vx ltac:(lia)). apply Z.bits_above_log2; [lia|].
          destruct (Z.eq_dec (Zmod.unsigned vx) 0) as [->|D]; [cbn; lia|].
          assert (Z.log2 (Zmod.unsigned vx) < Z.pos wx)%Z by (apply Z.log2_lt_pow2; lia). lia. }
        assert (A2 : Z.testbit (Zmod.unsigned vy) i = false).
        { pose proof (bits.unsigned_range vy ltac:(lia)). apply Z.bits_above_log2; [lia|].
          destruct (Z.eq_dec (Zmod.unsigned vy) 0) as [->|D]; [cbn; lia|].
          assert (Z.log2 (Zmod.unsigned vy) < Z.pos wx)%Z by (apply Z.log2_lt_pow2; lia). lia. }
        congruence.
  - unfold fullyKnown in K |- *.
    cbn [partialPayload knownMask fullMask valueWidth] in K |- *.
    apply N.eqb_eq, coversWidth_iff in K.
    assert (G : forall as1 as2 off,
      CoversWidth (N.shiftr m1 off) (fold_right (fun v n => (valueWidth v + n)%N) 0%N as1) ->
      (fix go (as1 as2 : list Value) (off : N) : Prop :=
        match as1, as2 with
        | [], [] => True
        | a :: t1, b :: t2 =>
            ValueLaneLe a (N.shiftr m1 off) b (N.shiftr m2 off) /\
            go t1 t2 (off + valueWidth a)%N
        | _, _ => False
        end) as1 as2 off ->
      CoversWidth (N.shiftr m2 off) (fold_right (fun v n => (valueWidth v + n)%N) 0%N as2) /\
      as1 = as2).
    { induction as1 as [|a t1 T]; intros [|b t2] off C P; cbn in P |- *; try contradiction.
      - split; [intros i I; lia|reflexivity].
      - destruct P as [AB Pt].
        assert (Ca : CoversWidth (N.shiftr m1 off) (valueWidth a)).
        { intros i I. apply C. cbn. lia. }
        assert (Ct : CoversWidth (N.shiftr m1 (off + valueWidth a))
          (fold_right (fun v n => (valueWidth v + n)%N) 0%N t1)).
        { intros i I. rewrite N.shiftr_spec'.
          pose proof (C (valueWidth a + i)%N ltac:(cbn; lia)) as Ci.
          rewrite N.shiftr_spec' in Ci.
          replace (i + (off + valueWidth a))%N with (valueWidth a + i + off)%N by lia.
          exact Ci. }
        assert (Fa : fullyKnown (mkPartialValue a (N.shiftr m1 off)) = true).
        { apply N.eqb_eq, coversWidth_iff. exact Ca. }
        destruct (IH _ _ _ _ AB Fa) as [Fb ->].
        apply N.eqb_eq, coversWidth_iff in Fb.
        destruct (T t2 (off + valueWidth b)%N Ct Pt) as [Cb ->].
        split; [|reflexivity]. intros i I.
        destruct (N.lt_ge_cases i (valueWidth b)) as [Li|Ge].
        + apply Fb. exact Li.
        + specialize (Cb (i - valueWidth b)%N ltac:(lia)).
          rewrite !N.shiftr_spec' in Cb |- *.
          replace (i + off)%N with (i - valueWidth b + (off + valueWidth b))%N by lia.
          exact Cb. }
    assert (K0 : CoversWidth (N.shiftr m1 0%N) (fold_right (fun v n => (valueWidth v + n)%N) 0%N xs)).
    { intros i I. rewrite N.shiftr_0_r. exact (K i I). }
    destruct (G xs ys 0%N K0 H) as [K2 ->]. split; [|reflexivity].
    apply N.eqb_eq, coversWidth_iff. intros i I. rewrite <- (N.shiftr_0_r m2). exact (K2 i I).
Qed.

Lemma pathOffset_leaf_bound path v off x :
  leafAt path v = Some x -> pathOffset path v = Some off ->
  (off + N.pos (szWidth x) <= valueWidth v)%N.
Proof.
  revert v off x. induction path as [|j path IH]; intros [a|xs] off x L P;
    cbn [leafAt valueAt pathOffset valueWidth] in L, P; try discriminate.
  - injection L as <-. injection P as <-. cbn. lia.
  - destruct (nth_error xs j) as [u|] eqn:U; [|discriminate].
    destruct (pathOffset path u) as [ou|] eqn:OU; [|discriminate].
    injection P as <-.
    unfold leafAt in L; cbn [valueAt] in L; rewrite U in L.
    specialize (IH u ou x L OU).
    assert (Sum : forall ys k u0, nth_error ys k = Some u0 ->
      (fold_right (fun w n => (valueWidth w + n)%N) 0%N (firstn k ys) + valueWidth u0 <=
       fold_right (fun w n => (valueWidth w + n)%N) 0%N ys)%N).
    { induction ys as [|a ys T]; intros [|k] u0 E; cbn in E |- *; try discriminate.
      - injection E as <-. lia.
      - specialize (T k u0 E). lia. }
    specialize (Sum xs j u U). cbn [valueWidth]. lia.
Qed.

Lemma valueLaneLe_slice v1 m1 v2 m2 lo w :
  ValueLaneLe v1 m1 v2 m2 ->
  SuccessLe (fun p1 p2 => ValueLaneLe (partialPayload p1) (knownMask p1) (partialPayload p2) (knownMask p2))
    (partialProject (mkPartialValue v1 m1) (Lanes lo w))
    (partialProject (mkPartialValue v2 m2) (Lanes lo w)).
Proof.
  intros H p1 R.
  destruct v1 as [x|xs], v2 as [y|ys]; cbn in H; try contradiction;
    unfold partialProject in R |- *; cbn [project partialPayload knownMask] in R |- *;
    try discriminate.
  unfold Operators.extract in R |- *.
  destruct H as [W B]. destruct (sliceBits lo w (szValue x)) as [sx|] eqn:Sx;
    unfold safe in R |- *; cbn [next] in R |- *; [|discriminate].
  injection R as <-.
  assert (Lo : (0 <= lo /\ lo + Z.pos w <= Z.pos (szWidth x))%Z).
  { unfold sliceBits in Sx. destruct (_ && _) eqn:C; [|discriminate].
    apply andb_true_iff in C as [C1 C2]. apply Z.leb_le in C1. apply Z.leb_le in C2. auto. }
  assert (Sy : exists sy, sliceBits lo w (szValue y) = Some sy).
  { unfold sliceBits. rewrite W in Lo.
    rewrite (proj2 (Z.leb_le _ _) (proj1 Lo)), (proj2 (Z.leb_le _ _) (proj2 Lo)). cbn. eauto. }
  destruct Sy as [sy Sy]. rewrite Sy. cbn [safe next].
  eexists. split; [reflexivity|]. cbn [partialPayload knownMask].
  split; [reflexivity|]. intros i I Hi.
  cbn [szWidth] in I.
  unfold fullMask, valueWidth, szWidth in Hi.
  rewrite N.land_spec, N.shiftr_spec', N.ones_spec_low in Hi by lia.
  apply andb_true_iff in Hi as [Hm _].
  assert (Hi' : N.testbit m1 (Z.to_N (lo + i)) = true).
  { replace (Z.to_N (lo + i)) with (Z.to_N i + Z.to_N lo)%N by lia. exact Hm. }
  destruct (B (lo + i)%Z ltac:(lia) Hi') as [M2 L].
  split.
  - unfold fullMask, valueWidth, szWidth.
    rewrite N.land_spec, N.shiftr_spec', N.ones_spec_low by lia.
    rewrite Bool.andb_true_r.
    replace (Z.to_N i + Z.to_N lo)%N with (Z.to_N (lo + i)) by lia. exact M2.
  - unfold sliceBits in Sx, Sy.
    rewrite (proj2 (Z.leb_le _ _) (proj1 Lo)), (proj2 (Z.leb_le _ _) (proj2 Lo)) in Sx.
    rewrite W in Lo.
    rewrite (proj2 (Z.leb_le _ _) (proj1 Lo)), (proj2 (Z.leb_le _ _) (proj2 Lo)) in Sy.
    injection Sx as <-. injection Sy as <-.
    unfold lane. cbn [szValue]. rewrite !bits.unsigned_of_Z.
    rewrite !Z.mod_pow2_bits_low by (cbn [szWidth] in *; lia).
    rewrite !Z.shiftr_spec by (cbn [szWidth] in *; lia). rewrite Z.add_comm. exact L.
Qed.

Lemma valueLaneLe_element v1 m1 v2 m2 i :
  ValueLaneLe v1 m1 v2 m2 ->
  SuccessLe (fun p1 p2 => ValueLaneLe (partialPayload p1) (knownMask p1) (partialPayload p2) (knownMask p2))
    (partialProject (mkPartialValue v1 m1) (ElementAt i))
    (partialProject (mkPartialValue v2 m2) (ElementAt i)).
Proof.
  intros H p1 R.
  destruct v1 as [x|xs], v2 as [y|ys]; cbn in H; try contradiction;
    unfold partialProject in R |- *; cbn [project partialPayload knownMask] in R |- *;
    try discriminate.
  destruct (nth_error xs i) as [a|] eqn:Ea; cbn [require next] in R; [|discriminate].
  injection R as <-.
  assert (Step : forall as1 as2 off k a,
    nth_error as1 k = Some a ->
    (fix go (as1 as2 : list Value) (off : N) : Prop :=
      match as1, as2 with
      | [], [] => True
      | a :: t1, b :: t2 =>
          ValueLaneLe a (N.shiftr m1 off) b (N.shiftr m2 off) /\
          go t1 t2 (off + valueWidth a)%N
      | _, _ => False
      end) as1 as2 off ->
    exists b, nth_error as2 k = Some b /\
      fold_right (fun w n => (valueWidth w + n)%N) 0%N (firstn k as1) =
      fold_right (fun w n => (valueWidth w + n)%N) 0%N (firstn k as2) /\
      ValueLaneLe a
        (N.shiftr m1 (off + fold_right (fun w n => (valueWidth w + n)%N) 0%N (firstn k as1)))
        b
        (N.shiftr m2 (off + fold_right (fun w n => (valueWidth w + n)%N) 0%N (firstn k as1)))).
  { induction as1 as [|x t1 T]; intros [|y t2] off [|k] a0 E P;
      cbn in E, P; try discriminate; try contradiction.
    - injection E as <-. destruct P as [XY _]. exists y. rewrite N.add_0_r. auto.
    - destruct P as [XY Pt]. destruct (T t2 (off + valueWidth x)%N k a0 E Pt) as [b [Eb [W AB]]].
      exists b. split; [exact Eb|]. split.
      + cbn. rewrite (valueLaneLe_width _ _ _ _ XY), W. reflexivity.
      + cbn [firstn fold_right].
        replace (off + (valueWidth x + fold_right (fun w n => (valueWidth w + n)%N) 0%N (firstn k t1)))%N
          with (off + valueWidth x + fold_right (fun w n => (valueWidth w + n)%N) 0%N (firstn k t1))%N by lia.
        exact AB. }
  destruct (Step xs ys 0%N i a Ea H) as [b [Eb [Wp AB]]].
  rewrite Eb. cbn [require next]. eexists. split; [reflexivity|].
  cbn [partialPayload knownMask]. rewrite N.add_0_l in AB. rewrite Wp in AB.
  eapply valueLaneLe_mask_ext; [|exact AB]. intros k K.
  rewrite (valueLaneLe_width _ _ _ _ AB) in *.
  split.
  - unfold fullMask. rewrite N.land_spec, N.ones_spec_low by (rewrite (valueLaneLe_width _ _ _ _ AB); exact K).
    rewrite Bool.andb_true_r. rewrite <- Wp. reflexivity.
  - unfold fullMask. rewrite N.land_spec, N.ones_spec_low by exact K.
    rewrite Bool.andb_true_r. reflexivity.
Qed.

Lemma valueLaneLe_arrayPart v1 m1 v2 m2 i n :
  ValueLaneLe v1 m1 v2 m2 ->
  SuccessLe (fun p1 p2 => ValueLaneLe (partialPayload p1) (knownMask p1) (partialPayload p2) (knownMask p2))
    (partialProject (mkPartialValue v1 m1) (ArrayPart i n))
    (partialProject (mkPartialValue v2 m2) (ArrayPart i n)).
Proof.
  intros H p1 R.
  destruct v1 as [x|xs], v2 as [y|ys]; cbn in H; try contradiction;
    unfold partialProject in R |- *; cbn [project partialPayload knownMask] in R |- *;
    try discriminate.
  injection R as <-.
  assert (Len : List.length xs = List.length ys).
  { assert (L0 : forall as1 as2 off,
      (fix go (as1 as2 : list Value) (off : N) : Prop :=
        match as1, as2 with
        | [], [] => True
        | a :: t1, b :: t2 =>
            ValueLaneLe a (N.shiftr m1 off) b (N.shiftr m2 off) /\
            go t1 t2 (off + valueWidth a)%N
        | _, _ => False end) as1 as2 off ->
      List.length as1 = List.length as2).
    { induction as1 as [|a t1 T]; intros [|b t2] off P; cbn in P |- *; try contradiction; auto.
      destruct P as [_ Pt]. f_equal. exact (T _ _ Pt). }
    exact (L0 xs ys 0%N H). }
  eexists. split; [reflexivity|]. cbn [partialPayload knownMask].
  assert (Pref : forall as1 as2 off k,
    (fix go (as1 as2 : list Value) (off : N) : Prop :=
      match as1, as2 with
      | [], [] => True
      | a :: t1, b :: t2 =>
          ValueLaneLe a (N.shiftr m1 off) b (N.shiftr m2 off) /\
          go t1 t2 (off + valueWidth a)%N
      | _, _ => False
      end) as1 as2 off ->
    fold_right (fun w n => (valueWidth w + n)%N) 0%N (firstn k as1) =
    fold_right (fun w n => (valueWidth w + n)%N) 0%N (firstn k as2) /\
    (fix go (as1 as2 : list Value) (off : N) : Prop :=
      match as1, as2 with
      | [], [] => True
      | a :: t1, b :: t2 =>
          ValueLaneLe a (N.shiftr m1 off) b (N.shiftr m2 off) /\
          go t1 t2 (off + valueWidth a)%N
      | _, _ => False
      end) (skipn k as1) (skipn k as2)
      (off + fold_right (fun w n => (valueWidth w + n)%N) 0%N (firstn k as1))%N).
  { induction as1 as [|a t1 T]; intros [|b t2] off [|k] P;
      cbn in P |- *; try contradiction; auto.
    - rewrite N.add_0_r. auto.
    - destruct P as [AB Pt]. destruct (T t2 (off + valueWidth a)%N k Pt) as [W Sk].
      split.
      + cbn. rewrite (valueLaneLe_width _ _ _ _ AB), W. reflexivity.
      + replace (off + (valueWidth a + fold_right (fun w n => (valueWidth w + n)%N) 0%N (firstn k t1)))%N
          with (off + valueWidth a + fold_right (fun w n => (valueWidth w + n)%N) 0%N (firstn k t1))%N by lia.
        exact Sk. }
  destruct (Pref xs ys 0%N i H) as [Wp Sk].
  rewrite N.add_0_l in Sk.
  assert (Take : forall as1 as2 off k,
    (fix go (as1 as2 : list Value) (off : N) : Prop :=
      match as1, as2 with
      | [], [] => True
      | a :: t1, b :: t2 =>
          ValueLaneLe a (N.shiftr m1 off) b (N.shiftr m2 off) /\
          go t1 t2 (off + valueWidth a)%N
      | _, _ => False
      end) as1 as2 off ->
    (fix go (as1 as2 : list Value) (off0 : N) : Prop :=
      match as1, as2 with
      | [], [] => True
      | a :: t1, b :: t2 =>
          ValueLaneLe a (N.shiftr (N.shiftr m1 off) off0) b (N.shiftr (N.shiftr m2 off) off0) /\
          go t1 t2 (off0 + valueWidth a)%N
      | _, _ => False
      end) (firstn k as1) (firstn k as2) 0%N).
  { induction as1 as [|a t1 T]; intros [|b t2] off [|k] P;
      cbn in P |- *; try contradiction; auto.
    destruct P as [AB Pt]. split.
    - exact AB.
    - specialize (T t2 (off + valueWidth a)%N k Pt).
      assert (Shift : forall l1 l2 s,
        (fix go (as1 as2 : list Value) (off0 : N) : Prop :=
          match as1, as2 with
          | [], [] => True
          | a0 :: u1, b0 :: u2 =>
              ValueLaneLe a0 (N.shiftr (N.shiftr m1 (off + valueWidth a)) off0)
                b0 (N.shiftr (N.shiftr m2 (off + valueWidth a)) off0) /\
              go u1 u2 (off0 + valueWidth a0)%N
          | _, _ => False
          end) l1 l2 s ->
        (fix go (as1 as2 : list Value) (off0 : N) : Prop :=
          match as1, as2 with
          | [], [] => True
          | a0 :: u1, b0 :: u2 =>
              ValueLaneLe a0 (N.shiftr (N.shiftr m1 off) off0)
                b0 (N.shiftr (N.shiftr m2 off) off0) /\
              go u1 u2 (off0 + valueWidth a0)%N
          | _, _ => False
          end) l1 l2 (valueWidth a + s)%N).
      { induction l1 as [|a0 u1 Q]; intros [|b0 u2] s R0; cbn in R0 |- *; try contradiction; auto.
        destruct R0 as [R1 R2]. split.
        - eapply valueLaneLe_mask_ext; [|exact R1]. intros j _.
          rewrite !N.shiftr_spec'.
          replace (j + s + (off + valueWidth a))%N with (j + (valueWidth a + s) + off)%N by lia.
          auto.
        - replace (valueWidth a + s + valueWidth a0)%N with (valueWidth a + (s + valueWidth a0))%N by lia.
          exact (Q u2 (s + valueWidth a0)%N R2). }
      pose proof (Shift _ _ 0%N T) as Sh. rewrite N.add_0_r in Sh. exact Sh. }
  pose proof (Take _ _ _ n Sk) as Tk.
  assert (TkV : ValueLaneLe
    (VArray (firstn n (skipn i xs)))
    (N.shiftr m1 (fold_right (fun w n => (valueWidth w + n)%N) 0%N (firstn i xs)))
    (VArray (firstn n (skipn i ys)))
    (N.shiftr m2 (fold_right (fun w n => (valueWidth w + n)%N) 0%N (firstn i xs)))) by exact Tk.
  eapply valueLaneLe_mask_ext; [|exact TkV]. intros k K.
  rewrite Wp.
  assert (W1 : valueWidth (VArray (firstn n (skipn i xs))) = valueWidth (VArray (firstn n (skipn i ys)))).
  { apply valueLaneLe_width in TkV. exact TkV. }
  split.
  - unfold fullMask. rewrite N.land_spec, N.ones_spec_low by exact K.
    symmetry; apply Bool.andb_true_r.
  - unfold fullMask. rewrite N.land_spec, N.ones_spec_low by (rewrite <- W1; exact K).
    symmetry; apply Bool.andb_true_r.
Qed.

Lemma valueLaneLe_observationLe v1 m1 v2 m2 :
  ValueLaneLe v1 m1 v2 m2 ->
  ObservationLe (Done (mkPartialValue v1 m1)) (Done (mkPartialValue v2 m2)).
Proof.
  intros H ss. revert v1 m1 v2 m2 H.
  induction ss as [|s ss IH]; intros v1 m1 v2 m2 H; cbn [projectionReplay].
  - intros x X. cbn [next] in X |- *.
    destruct (demand_sound _ _ X) as [Fk Ex].
    destruct (valueLaneLe_fullyKnown _ _ _ _ H Fk) as [K <-].
    eexists. split; [unfold demand; rewrite K; reflexivity|exact Ex].
  - destruct s as [l|u].
    + cbn [next projectionStep partialPayload knownMask].
      intros x X.
      destruct (checked l v1) as [w| | | |] eqn:C1; cbn [next] in X.
      * apply checked_done in C1 as [<- F].
        pose proof (valueLaneLe_conforms l v1 m1 v2 m2 (proj2 (conforms_exact l v1) F) H) as F2.
        rewrite (proj2 (checked_done l v2 v2) (conj eq_refl (proj1 (conforms_exact l v2) F2))). cbn [next].
        exact (IH _ _ _ _ H x X).
      * exfalso. eapply projectionReplay_failure; [|exact X]. intros; discriminate.
      * exfalso. eapply projectionReplay_failure; [|exact X]. intros; discriminate.
      * exfalso. eapply projectionReplay_failure; [|exact X]. intros; discriminate.
      * exfalso. eapply projectionReplay_failure; [|exact X]. intros; discriminate.
    + cbn [next projectionStep].
      assert (P : SuccessLe (fun p1 p2 => ValueLaneLe (partialPayload p1) (knownMask p1) (partialPayload p2) (knownMask p2))
        (partialProject (mkPartialValue v1 m1) u) (partialProject (mkPartialValue v2 m2) u)).
      { destruct u; [apply valueLaneLe_slice|apply valueLaneLe_element|apply valueLaneLe_arrayPart]; exact H. }
      intros x X.
      destruct (partialProject (mkPartialValue v1 m1) u) as [p1| | | |] eqn:P1.
      * destruct (P p1 eq_refl) as [p2 [P2 L]]. rewrite P2.
        destruct p1, p2. exact (IH _ _ _ _ L x X).
      * exfalso. eapply projectionReplay_failure; [|exact X]. intros; discriminate.
      * exfalso. eapply projectionReplay_failure; [|exact X]. intros; discriminate.
      * exfalso. eapply projectionReplay_failure; [|exact X]. intros; discriminate.
      * exfalso. eapply projectionReplay_failure; [|exact X]. intros; discriminate.
Qed.

Definition SlotExtension d (e f : PartialEnv) (k : Slot) : Prop :=
  match lookup (partialData e) k, lookup (partialData f) k with
  | None, None => True
  | None, Some v2 =>
      forall decl l,
        table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d) = Some decl ->
        shapeOf d (symbol_type decl) = Some l ->
        conforms l v2 = true
  | Some v1, Some v2 => ValueLaneLe v1 (maskAt e k) v2 (maskAt f k)
  | Some _, None => False
  end.

Definition LayoutExtension d (e f : PartialEnv) : Prop :=
  forall k, SlotExtension d e f k.

Lemma layoutExtension_refl d e : LayoutExtension d e e.
Proof.
  intro k. unfold SlotExtension.
  destruct (lookup (partialData e) k); [apply valueLaneLe_refl|exact I].
Qed.

Lemma layoutExtension_observe d e f :
  LayoutExtension d e f -> StorageObservationLe e f.
Proof.
  intros H k. specialize (H k). unfold SlotExtension in H. unfold partialLookup.
  destruct (lookup (partialData e) k) as [v1|] eqn:E1;
    destruct (lookup (partialData f) k) as [v2|] eqn:E2; cbn [option_map fetch].
  - apply valueLaneLe_observationLe. exact H.
  - contradiction.
  - apply observation_impossible. intros; discriminate.
  - apply observation_impossible. intros; discriminate.
Qed.

Lemma layoutExtension_bind_general d e f k v1 m1 v2 m2 :
  ValueLaneLe v1 m1 v2 m2 ->
  LayoutExtension d e f ->
  LayoutExtension d (bindPartial e k v1 m1) (bindPartial f k v2 m2).
Proof.
  intros Lv H j. unfold SlotExtension.
  destruct (lane_slot_dec k j) as [->|Ne].
  - rewrite !bindPartial_data, !lookup_bind, !maskAt_bind_same. exact Lv.
  - rewrite !bindPartial_data, !lookup_other, !maskAt_bind_other by exact Ne. apply H.
Qed.

Lemma layoutExtension_bind_same_mask d e f k v m :
  LayoutExtension d e f ->
  LayoutExtension d (bindPartial e k v m) (bindPartial f k v m).
Proof.
  intro H. apply layoutExtension_bind_general; [apply valueLaneLe_refl|exact H].
Qed.

Lemma layoutExtension_forget d e f i :
  LayoutExtension d e f -> LayoutExtension d (forgetPartial e i) (forgetPartial f i).
Proof.
  intros H [s|s].
  - exact (H (InstanceSlot s)).
  - unfold SlotExtension. destruct (symbol_id_eq_dec s i) as [->|Ne].
    + cbn [forgetPartial partialData forgetLocal lookup locals].
      rewrite !PositiveMap.grs. exact I.
    + assert (K : symbolKey s <> symbolKey i) by (intro E; apply symbolKey_inj in E; contradiction).
      specialize (H (LocalSlot s)). unfold SlotExtension in H.
      cbn [forgetPartial partialData forgetLocal lookup locals] in H |- *.
      rewrite !PositiveMap.gro by exact K.
      unfold maskAt in H |- *.
      cbn [forgetPartial partialData forgetLocal lookup locals maskEntry localMasks].
      rewrite !PositiveMap.gro by exact K. exact H.
Qed.

Lemma layoutExtension_fresh d e f :
  LayoutExtension d e f -> LayoutExtension d (freshPartial e) (freshPartial f).
Proof.
  intros H [s|s].
  - exact (H (InstanceSlot s)).
  - unfold SlotExtension. cbn [freshPartial partialData freshFrame lookup locals].
    rewrite !PositiveMap.gempty. exact I.
Qed.

Lemma zeroValue_conforms l : conforms l (zeroValue l) = true.
Proof.
  induction l as [p|r el IH]; cbn [zeroValue conforms].
  - apply Pos.eqb_refl.
  - rewrite repeat_length, N2Nat.id, N.eqb_refl. cbn.
    apply forallb_forall. intros v Hv. apply repeat_spec in Hv. now subst.
Qed.

Lemma layoutExtension_allocate d e f k :
  LayoutExtension d e f ->
  SuccessLe (LayoutExtension d) (allocateSlot d e k) (allocateSlot d f k).
Proof.
  intros H. pose proof (H k) as Hk. unfold SlotExtension in Hk.
  unfold allocateSlot.
  destruct (lookup (partialData e) k) as [v1|] eqn:E1;
    destruct (lookup (partialData f) k) as [v2|] eqn:E2; cbn [next].
  - intros x [= <-]. exists f. split; [reflexivity|exact H].
  - contradiction.
  - destruct (table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d)) as [decl|] eqn:D;
      cbn [require next]; [|intros x X; discriminate].
    destruct (shapeOf d (symbol_type decl)) as [l|] eqn:L;
      cbn [require next]; [|intros x X; discriminate].
    intros x [= <-]. exists f. split; [reflexivity|].
    intro j. unfold SlotExtension. destruct (lane_slot_dec k j) as [->|Ne].
    + rewrite bindPartial_data, lookup_bind, maskAt_bind_same, E2.
      apply valueLaneLe_zero with (l := l). exact (Hk decl l eq_refl L).
    + rewrite bindPartial_data, lookup_other, maskAt_bind_other by exact Ne. apply H.
  - destruct (table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d)) as [decl|] eqn:D;
      cbn [require next]; [|intros x X; discriminate].
    destruct (shapeOf d (symbol_type decl)) as [l|] eqn:L;
      cbn [require next]; [|intros x X; discriminate].
    intros x [= <-]. eexists. split; [reflexivity|].
    apply layoutExtension_bind_same_mask. exact H.
Qed.

Lemma insertBits_lane x lo pay i :
  (0 <= lo)%Z -> (lo + Z.pos (szWidth pay) <= Z.pos (szWidth x))%Z ->
  (0 <= i < Z.pos (szWidth x))%Z ->
  lane (szValue (insertBits x lo pay)) i =
    if (lo <=? i)%Z && (i <? lo + Z.pos (szWidth pay))%Z
    then lane (szValue pay) (i - lo)
    else lane (szValue x) i.
Proof.
  intros Lo Hi I. unfold insertBits. cbn [szValue].
  unfold patch, lane. rewrite bits.unsigned_or, !bits.unsigned_and,
    bits.unsigned_not, Z.lor_spec, !Z.land_spec, Z.ldiff_spec,
    Z.ones_spec_low by lia.
  rewrite !bits.unsigned_of_Z, !Z.mod_pow2_bits_low by lia.
  destruct (Z_lt_ge_dec i lo) as [L|Ge].
  - assert (B : (lo <=? i)%Z && (i <? lo + Z.pos (szWidth pay))%Z = false).
    { rewrite andb_false_iff, Z.leb_gt. left. exact L. }
    rewrite B, !Z.shiftl_spec_low by lia.
    destruct (Z.testbit (Zmod.unsigned (szValue x)) i); reflexivity.
  - destruct (Z_lt_ge_dec i (lo + Z.pos (szWidth pay))) as [U|U].
    + assert (B : (lo <=? i)%Z && (i <? lo + Z.pos (szWidth pay))%Z = true).
      { apply andb_true_iff. split; [apply Z.leb_le|apply Z.ltb_lt]; lia. }
      rewrite B, !Z.shiftl_spec by lia. rewrite Z.ones_spec_low by lia.
      destruct (Z.testbit (Zmod.unsigned (szValue pay)) (i - lo)),
               (Z.testbit (Zmod.unsigned (szValue x)) i); reflexivity.
    + assert (B : (lo <=? i)%Z && (i <? lo + Z.pos (szWidth pay))%Z = false).
      { rewrite andb_false_iff, Z.ltb_ge. right. lia. }
      rewrite B, !Z.shiftl_spec by lia. rewrite Z.ones_spec_high by lia.
      rewrite !Bool.andb_false_r, !Bool.orb_false_r, !Bool.andb_true_r. reflexivity.
Qed.

Lemma valueLaneLe_replace_insert path lo pay v1 m1 v2 m2 x1 x2 off v1' v2' :
  ValueLaneLe v1 m1 v2 m2 ->
  (0 <= lo)%Z ->
  leafAt path v1 = Some x1 ->
  leafAt path v2 = Some x2 ->
  pathOffset path v1 = Some off ->
  (lo + Z.pos (szWidth pay) <= Z.pos (szWidth x1))%Z ->
  replaceLeaf path (insertBits x1 lo pay) v1 = Some v1' ->
  replaceLeaf path (insertBits x2 lo pay) v2 = Some v2' ->
  let written := N.shiftl (N.ones (N.pos (szWidth pay))) (off + Z.to_N lo)%N in
  ValueLaneLe v1' (N.lor m1 written) v2' (N.lor m2 written).
Proof.
  revert v1 m1 v2 m2 x1 x2 off v1' v2'.
  induction path as [|j path IH];
    intros [a1|as1] m1 [a2|as2] m2 x1 x2 off v1' v2' H Lo L1 L2 P1 Hi R1 R2;
    cbn in H, L1, L2, P1, R1, R2; try contradiction; try discriminate.
  - injection L1 as <-. injection L2 as <-. injection P1 as <-.
    destruct H as [W B].
    destruct (Pos.eq_dec _ _) as [_|Ne]; [|congruence].
    destruct (Pos.eq_dec _ _) as [_|Ne2]; [|congruence].
    injection R1 as <-. injection R2 as <-.
    cbn [ValueLaneLe]. split; [exact W|].
    intros i I Hm. cbn [szWidth insertBits] in I. rewrite N.add_0_l in Hm |- *.
    rewrite !N.lor_spec in Hm |- *.
    destruct (Z_lt_ge_dec i lo) as [Lt|Ge].
    + assert (Wf : N.testbit (N.shiftl (N.ones (N.pos (szWidth pay))) (Z.to_N lo)) (Z.to_N i) = false).
      { apply N.shiftl_spec_low. lia. }
      rewrite Wf, Bool.orb_false_r in Hm |- *.
      destruct (B i I Hm) as [M2 L]. split; [exact M2|].
      rewrite !insertBits_lane by lia.
      assert (Cond : (lo <=? i)%Z && (i <? lo + Z.pos (szWidth pay))%Z = false).
      { apply andb_false_iff. left. apply Z.leb_gt. exact Lt. }
      now rewrite Cond.
    + destruct (Z_lt_ge_dec i (lo + Z.pos (szWidth pay))) as [In|Out].
      * assert (Wt : N.testbit (N.shiftl (N.ones (N.pos (szWidth pay))) (Z.to_N lo)) (Z.to_N i) = true).
        { rewrite N.shiftl_spec_high' by lia. apply N.ones_spec_low. lia. }
        rewrite Wt, Bool.orb_true_r. split; [reflexivity|].
        rewrite !insertBits_lane by (rewrite <- ?W; lia).
        assert (Cond : (lo <=? i)%Z && (i <? lo + Z.pos (szWidth pay))%Z = true).
        { apply andb_true_iff. split; [apply Z.leb_le|apply Z.ltb_lt]; lia. }
        now rewrite Cond.
      * assert (Wf : N.testbit (N.shiftl (N.ones (N.pos (szWidth pay))) (Z.to_N lo)) (Z.to_N i) = false).
        { rewrite N.shiftl_spec_high' by lia. apply N.ones_spec_high. lia. }
        rewrite Wf, Bool.orb_false_r in Hm |- *.
        destruct (B i I Hm) as [M2 L]. split; [exact M2|].
        rewrite !insertBits_lane by (rewrite <- ?W; lia).
        assert (Cond : (lo <=? i)%Z && (i <? lo + Z.pos (szWidth pay))%Z = false).
        { apply andb_false_iff. right. apply Z.ltb_ge. lia. }
        now rewrite Cond.
  - destruct (nth_error as1 j) as [u1|] eqn:U1; [|discriminate].
    destruct (nth_error as2 j) as [u2|] eqn:U2; [|discriminate].
    destruct (pathOffset path u1) as [ou|] eqn:OU; [|discriminate].
    injection P1 as <-.
    destruct (replaceLeaf path (insertBits x1 lo pay) u1) as [u1'|] eqn:Ru1; [|discriminate].
    destruct (replaceLeaf path (insertBits x2 lo pay) u2) as [u2'|] eqn:Ru2; [|discriminate].
    injection R1 as <-. injection R2 as <-.
    unfold leafAt in L1, L2; cbn [valueAt] in L1, L2; rewrite U1 in L1; rewrite U2 in L2.
    pose proof (pathOffset_leaf_bound _ _ _ _ L1 OU) as Bnd.
    set (DisjOutside := fun (w0 off0 sz0 : N) =>
      (off0 + sz0 <= w0)%N \/ (w0 + N.pos (szWidth pay) <= off0)%N).
    assert (Untouched : forall l1 l2 off0 w0,
      (forall k, (k < fold_right (fun v n => (valueWidth v + n)%N) 0%N l1)%N ->
        N.testbit (N.shiftl (N.ones (N.pos (szWidth pay))) w0) (off0 + k) = false) ->
      (fix go (ys1 ys2 : list Value) (base : N) : Prop :=
        match ys1, ys2 with
        | [], [] => True
        | a :: t1, b :: t2 =>
            ValueLaneLe a (N.shiftr m1 base) b (N.shiftr m2 base) /\
            go t1 t2 (base + valueWidth a)%N
        | _, _ => False
        end) l1 l2 off0 ->
      (fix go (ys1 ys2 : list Value) (base : N) : Prop :=
        match ys1, ys2 with
        | [], [] => True
        | a :: t1, b :: t2 =>
            ValueLaneLe a (N.shiftr (N.lor m1 (N.shiftl (N.ones (N.pos (szWidth pay))) w0)) base)
              b (N.shiftr (N.lor m2 (N.shiftl (N.ones (N.pos (szWidth pay))) w0)) base) /\
            go t1 t2 (base + valueWidth a)%N
        | _, _ => False
        end) l1 l2 off0).
    { induction l1 as [|c1 s1 Q]; intros [|c2 s2] off0 w0 F P; cbn [fold_right firstn setNth nth_error] in P |- *; try contradiction; auto.
      destruct P as [P1 P2]. split.
      - eapply valueLaneLe_mask_ext; [|exact P1]. intros idx Idx.
        assert (Zf : N.testbit (N.shiftl (N.ones (N.pos (szWidth pay))) w0) (off0 + idx) = false).
        { apply F. cbn [fold_right]. lia. }
        split; rewrite !N.shiftr_spec', N.lor_spec, (N.add_comm idx off0), Zf, Bool.orb_false_r; reflexivity.
      - apply Q; [|exact P2]. intros idx Idx.
        replace (off0 + valueWidth c1 + idx)%N with (off0 + (valueWidth c1 + idx))%N by lia.
        apply F. cbn [fold_right]. lia. }
    assert (Main : forall ys1 ys2 k base,
      nth_error ys1 k = Some u1 -> nth_error ys2 k = Some u2 ->
      (fix go (as1 as2 : list Value) (off : N) : Prop :=
        match as1, as2 with
        | [], [] => True
        | a :: t1, b :: t2 =>
            ValueLaneLe a (N.shiftr m1 off) b (N.shiftr m2 off) /\
            go t1 t2 (off + valueWidth a)%N
        | _, _ => False
        end) ys1 ys2 base ->
      let w0 := (base + fold_right (fun v n => (valueWidth v + n)%N) 0%N (firstn k ys1) + ou + Z.to_N lo)%N in
      (fix go (as1 as2 : list Value) (off : N) : Prop :=
        match as1, as2 with
        | [], [] => True
        | a :: t1, b :: t2 =>
            ValueLaneLe a (N.shiftr (N.lor m1 (N.shiftl (N.ones (N.pos (szWidth pay))) w0)) off)
              b (N.shiftr (N.lor m2 (N.shiftl (N.ones (N.pos (szWidth pay))) w0)) off) /\
            go t1 t2 (off + valueWidth a)%N
        | _, _ => False
        end) (setNth k u1' ys1) (setNth k u2' ys2) base).
    { clear -IH Lo L1 L2 OU Hi Bnd Ru1 Ru2 Untouched.
      induction ys1 as [|a1 t1 T]; intros [|a2 t2] [|k] base E1 E2 P;
        cbn [fold_right firstn setNth nth_error] in E1, E2, P; try discriminate; try contradiction.
      - injection E1 as <-. injection E2 as <-. destruct P as [AB Pt].
        cbn [setNth firstn fold_right]. rewrite N.add_0_r.
        pose proof (IH a1 (N.shiftr m1 base) a2 (N.shiftr m2 base) x1 x2 ou u1' u2'
          AB Lo L1 L2 OU Hi Ru1 Ru2) as Mid.
        pose proof (replaceLeaf_valueWidth _ _ _ _ Ru1) as Wu1.
        split.
        + eapply valueLaneLe_mask_ext; [|exact Mid]. intros idx _.
          split; rewrite !N.shiftr_spec', !N.lor_spec, !N.shiftr_spec'; f_equal.
          * replace (idx + base)%N with (base + idx)%N by lia.
            destruct (N.lt_ge_cases (base + idx) (base + ou + Z.to_N lo)) as [Lt|Ge].
            -- rewrite !N.shiftl_spec_low by lia. reflexivity.
            -- rewrite !N.shiftl_spec_high' by lia.
               replace (base + idx - (base + ou + Z.to_N lo))%N with (idx - (ou + Z.to_N lo))%N by lia.
               reflexivity.
          * replace (idx + base)%N with (base + idx)%N by lia.
            destruct (N.lt_ge_cases (base + idx) (base + ou + Z.to_N lo)) as [Lt|Ge].
            -- rewrite !N.shiftl_spec_low by lia. reflexivity.
            -- rewrite !N.shiftl_spec_high' by lia.
               replace (base + idx - (base + ou + Z.to_N lo))%N with (idx - (ou + Z.to_N lo))%N by lia.
               reflexivity.
        + rewrite Wu1. apply Untouched; [|exact Pt]. intros idx _.
          rewrite N.shiftl_spec_high' by lia. apply N.ones_spec_high. lia.
      - destruct P as [AB Pt].
        specialize (T t2 k (base + valueWidth a1)%N E1 E2 Pt).
        cbn [setNth firstn fold_right]. split.
        + eapply valueLaneLe_mask_ext; [|exact AB]. intros idx Idx.
          assert (Zf : N.testbit (N.shiftl (N.ones (N.pos (szWidth pay)))
            (base + (valueWidth a1 + fold_right (fun v n => (valueWidth v + n)%N) 0%N (firstn k t1)) + ou + Z.to_N lo))
            (base + idx) = false).
          { apply N.shiftl_spec_low. lia. }
          split; rewrite !N.shiftr_spec', N.lor_spec, (N.add_comm idx base), Zf, Bool.orb_false_r; reflexivity.
        + eapply (eq_ind _ (fun w0 =>
            (fix go (as1 as2 : list Value) (off : N) : Prop :=
              match as1, as2 with
              | [], [] => True
              | a :: u1, b :: u2 =>
                  ValueLaneLe a (N.shiftr (N.lor m1 (N.shiftl (N.ones (N.pos (szWidth pay))) w0)) off)
                    b (N.shiftr (N.lor m2 (N.shiftl (N.ones (N.pos (szWidth pay))) w0)) off) /\
                  go u1 u2 (off + valueWidth a)%N
              | _, _ => False
              end) (setNth k u1' t1) (setNth k u2' t2) (base + valueWidth a1)%N) T).
          lia. }
    pose proof (Main as1 as2 j 0%N U1 U2 H) as Res.
    cbn [ValueLaneLe]. exact Res.
Qed.

Lemma replaceLeaf_conforms path l v y v' :
  conforms l v = true ->
  (forall x, leafAt path v = Some x -> szWidth y = szWidth x) ->
  replaceLeaf path y v = Some v' ->
  conforms l v' = true.
Proof.
  revert l v v'. induction path as [|j path IH]; intros [p|r el] [x|xs] v' C W R;
    cbn in C, R; try discriminate.
  - destruct (Pos.eq_dec _ _) as [Eq|]; [|discriminate].
    injection R as <-. specialize (W x eq_refl). cbn [conforms] in C |- *.
    rewrite W. exact C.
  - apply andb_true_iff in C as [Len All]. apply N.eqb_eq in Len.
    destruct (nth_error xs j) as [u|] eqn:U; [|discriminate].
    destruct (replaceLeaf path y u) as [u'|] eqn:Ru; [|discriminate].
    injection R as <-.
    assert (Fu : conforms el u = true).
    { rewrite forallb_forall in All. apply All. now apply nth_error_In in U. }
    assert (Fu' : conforms el u' = true).
    { eapply IH; [exact Fu| |exact Ru]. intros x Hx.
      apply W. unfold leafAt; cbn [valueAt]; now rewrite U. }
    assert (LenSet : forall (ys : list Value) k z, List.length (setNth k z ys) = List.length ys).
    { clear. intros ys; induction ys; destruct k; cbn; auto. }
    assert (AllSet : forall (ys : list Value) k z, forallb (conforms el) ys = true ->
      conforms el z = true -> forallb (conforms el) (setNth k z ys) = true).
    { clear. induction ys as [|a ys Q]; intros [|k] z F Z; cbn in F |- *; auto.
      - apply andb_true_iff in F as [_ Ft]. now rewrite Z, Ft.
      - apply andb_true_iff in F as [Fa Ft]. now rewrite Fa, (Q k z Ft Z). }
    cbn [conforms]. rewrite LenSet, Len, N.eqb_refl. apply AllSet; assumption.
Qed.

Lemma valueLaneLe_leaf_eq path v1 m1 v2 m2 x1 off :
  ValueLaneLe v1 m1 v2 m2 ->
  leafAt path v1 = Some x1 ->
  pathOffset path v1 = Some off ->
  exists x2,
    leafAt path v2 = Some x2 /\
    pathOffset path v2 = Some off /\
    szWidth x1 = szWidth x2 /\
    (forall i, (0 <= i < Z.pos (szWidth x1))%Z ->
      N.testbit m1 (off + Z.to_N i) = true ->
      N.testbit m2 (off + Z.to_N i) = true /\ lane (szValue x1) i = lane (szValue x2) i).
Proof.
  revert v1 m1 v2 m2 off. induction path as [|j rest IH];
    intros [a1|as1] m1 [a2|as2] m2 off H L P; cbn in H, L, P;
    try contradiction; try discriminate.
  - injection L as <-. injection P as <-. destruct H as [W B].
    exists a2. split; [reflexivity|]. split; [reflexivity|]. split; [exact W|].
    intros i I Hm.
    rewrite N.add_0_l in Hm |- *. exact (B i I Hm).
  - destruct (nth_error as1 j) as [u1|] eqn:U1; [|discriminate].
    destruct (pathOffset rest u1) as [ou|] eqn:OU; [|discriminate].
    injection P as <-. unfold leafAt in L; cbn [valueAt] in L; rewrite U1 in L.
    assert (Step : forall ys1 ys2 k base,
      nth_error ys1 k = Some u1 ->
      (fix go (l1 l2 : list Value) (o : N) : Prop :=
        match l1, l2 with
        | [], [] => True
        | a :: t1, b :: t2 =>
            ValueLaneLe a (N.shiftr m1 o) b (N.shiftr m2 o) /\
            go t1 t2 (o + valueWidth a)%N
        | _, _ => False
        end) ys1 ys2 base ->
      exists u2,
        nth_error ys2 k = Some u2 /\
        fold_right (fun v n => (valueWidth v + n)%N) 0%N (firstn k ys1) =
        fold_right (fun v n => (valueWidth v + n)%N) 0%N (firstn k ys2) /\
        ValueLaneLe u1 (N.shiftr m1 (base + fold_right (fun v n => (valueWidth v + n)%N) 0%N (firstn k ys1)))
          u2 (N.shiftr m2 (base + fold_right (fun v n => (valueWidth v + n)%N) 0%N (firstn k ys1)))).
    { induction ys1 as [|c1 t1 T]; intros [|c2 t2] [|k] base E1 P0;
        cbn in E1, P0; try discriminate; try contradiction.
      - injection E1 as <-. destruct P0 as [AB _]. exists c2.
        rewrite N.add_0_r. auto.
      - destruct P0 as [AB Pt]. destruct (T t2 k (base + valueWidth c1)%N E1 Pt) as [u2 [E2 [Wp Hu]]].
        exists u2. cbn [firstn fold_right]. rewrite (valueLaneLe_width _ _ _ _ AB), Wp.
        split; [exact E2|]. split; [reflexivity|].
        replace (base + (valueWidth c2 + fold_right (fun v n => (valueWidth v + n)%N) 0%N (firstn k t2)))%N
          with (base + valueWidth c2 + fold_right (fun v n => (valueWidth v + n)%N) 0%N (firstn k t2))%N by lia.
        rewrite <- (valueLaneLe_width _ _ _ _ AB), <- Wp. exact Hu. }
    destruct (Step as1 as2 j 0%N U1 H) as [u2 [U2 [Wp Hu]]].
    rewrite N.add_0_l in Hu.
    destruct (IH u1 _ u2 _ ou Hu L OU) as [x2 [Lx [Px [Wx Bx]]]].
    exists x2. split.
    + unfold leafAt; cbn [valueAt]; now rewrite U2.
    + split; [cbn [pathOffset]; rewrite U2, Px, Wp; reflexivity|].
      split; [exact Wx|]. intros i I Hm.
      specialize (Bx i I). rewrite !N.shiftr_spec' in Bx.
      replace (fold_right (fun v n => (valueWidth v + n)%N) 0%N (firstn j as1) + ou + Z.to_N i)%N
        with (ou + Z.to_N i + fold_right (fun v n => (valueWidth v + n)%N) 0%N (firstn j as1))%N in Hm |- * by lia.
      exact (Bx Hm).
Qed.

Lemma layoutExtension_depositOne d e f w :
  LayoutExtension d e f ->
  SuccessLe (LayoutExtension d) (depositOne d e w) (depositOne d f w).
Proof.
  intro H. unfold depositOne.
  eapply success_bind; [apply layoutExtension_allocate; exact H|].
  intros a b Hab.
  unfold SuccessLe.
  destruct (lookup (partialData a) (slot (leaf (region w)))) as [old1|] eqn:O1;
    cbn [fetch next]; [|intros z Z; discriminate].
  pose proof (Hab (slot (leaf (region w)))) as Hv. unfold SlotExtension in Hv. rewrite O1 in Hv.
  destruct (lookup (partialData b) (slot (leaf (region w)))) as [old2|] eqn:O2;
    [|contradiction].
  cbn [fetch next].
  destruct (pathOffset (positions (leaf (region w))) old1) as [off|] eqn:P1;
    cbn [require next]; [|intros z Z; discriminate].
  unfold Prepare.depositOne, readLeaf. rewrite O1, O2.
  destruct (leafAt (positions (leaf (region w))) old1) as [x1|] eqn:L1;
    cbn [fetch next]; [|intros z Z; discriminate].
  destruct (valueLaneLe_leaf_eq _ _ _ _ _ _ _ Hv L1 P1) as [x2 [L2 [P2 [Wx Bx]]]].
  rewrite P2, L2. cbn [fetch require next].
  destruct (Pos.eqb (szWidth (payload w)) (spanWidth (region w)) &&
            (0 <=? startBit (region w))%Z &&
            (bitLimit (region w) <=? Z.pos (szWidth x1))%Z) eqn:Bnd;
    cbn [next]; [|intros z Z; discriminate].
  rewrite <- Wx, Bnd. cbn [next].
  apply andb_true_iff in Bnd as [Bnd Hi].
  apply andb_true_iff in Bnd as [EqW Lo].
  apply Pos.eqb_eq in EqW. apply Z.leb_le in Lo. apply Z.leb_le in Hi.
  unfold bitLimit in Hi.
  unfold writeLeaf. rewrite O1, O2.
  assert (R1_ex : forall r1,
    replaceLeaf (positions (leaf (region w))) (insertBits x1 (startBit (region w)) (payload w)) old1 = Some r1 ->
    exists r2, replaceLeaf (positions (leaf (region w))) (insertBits x2 (startBit (region w)) (payload w)) old2 = Some r2).
  { clear -L1 L2 Hv Wx.
    assert (Gen : forall path v1 m1 v2 m2,
      ValueLaneLe v1 m1 v2 m2 ->
      leafAt path v1 = Some x1 ->
      leafAt path v2 = Some x2 ->
      forall r1,
      replaceLeaf path (insertBits x1 (startBit (region w)) (payload w)) v1 = Some r1 ->
      exists r2, replaceLeaf path (insertBits x2 (startBit (region w)) (payload w)) v2 = Some r2).
    { induction path as [|j path IH];
        intros [a1|as1] m1 [a2|as2] m2 Hv0 L10 L20 r1 R1; cbn in Hv0, L10, L20, R1; try contradiction; try discriminate.
      - injection L10 as <-. injection L20 as <-. cbn [replaceLeaf].
        eexists. destruct (Pos.eq_dec (szWidth a2) (szWidth (insertBits a2 (startBit (region w)) (payload w)))) as [_|Ne2];
          [reflexivity|exfalso; apply Ne2; reflexivity].
      - destruct (nth_error as1 j) as [u1|] eqn:U1; [|discriminate].
        destruct (nth_error as2 j) as [u2|] eqn:U2;
          [|unfold leafAt in L20; cbn [valueAt] in L20; rewrite U2 in L20; discriminate].
        destruct (replaceLeaf path _ u1) as [u1'|] eqn:Ru1; [|discriminate].
        unfold leafAt in L10, L20; cbn [valueAt] in L10, L20; rewrite U1 in L10; rewrite U2 in L20.
        assert (Sub : forall ys1 ys2 k base,
          nth_error ys1 k = Some u1 -> nth_error ys2 k = Some u2 ->
          (fix go (l1 l2 : list Value) (off : N) : Prop :=
            match l1, l2 with
            | [], [] => True
            | a :: t1, b :: t2 => ValueLaneLe a (N.shiftr m1 off) b (N.shiftr m2 off) /\ go t1 t2 (off + valueWidth a)%N
            | _, _ => False end) ys1 ys2 base ->
          exists o, ValueLaneLe u1 (N.shiftr m1 o) u2 (N.shiftr m2 o)).
        { induction ys1 as [|c1 t1 T]; intros [|c2 t2] [|k] base E1 E2 P;
            cbn in E1, E2, P; try discriminate; try contradiction.
          - injection E1 as <-. injection E2 as <-. exists base. exact (proj1 P).
          - exact (T t2 k (base + valueWidth c1)%N E1 E2 (proj2 P)). }
        destruct (Sub as1 as2 j 0%N U1 U2 Hv0) as [o Hu].
        destruct (IH _ _ _ _ Hu L10 L20 _ Ru1) as [u2' Ru2].
        cbn [replaceLeaf]. rewrite U2, Ru2. cbn [option_map]. eexists; reflexivity. }
    exact (Gen _ _ _ _ _ Hv L1 L2). }
  destruct (replaceLeaf (positions (leaf (region w)))
    (insertBits x1 (startBit (region w)) (payload w)) old1) as [r1|] eqn:R1;
    cbn [option_map require next]; [|intros z Z; discriminate].
  destruct (R1_ex r1 eq_refl) as [r2 R2].
  rewrite R2. cbn [option_map require next].
  rewrite !lookup_bind. cbn [fetch next].
  intros z [= <-]. eexists. split; [reflexivity|].
  set (written := N.shiftl (N.ones (N.pos (spanWidth (region w))))
    (off + Z.to_N (startBit (region w)))%N).
  assert (WrEq : written = N.shiftl (N.ones (N.pos (szWidth (payload w))))
    (off + Z.to_N (startBit (region w)))%N).
  { unfold written. now rewrite EqW. }
  apply layoutExtension_bind_general.
  - apply valueLaneLe_canonical. rewrite WrEq.
    eapply valueLaneLe_replace_insert;
      [exact Hv|exact Lo|exact L1|exact L2|exact P1|lia|exact R1|exact R2].
  - exact Hab.
Qed.

Lemma layoutExtension_deposit d e f ws :
  LayoutExtension d e f ->
  SuccessLe (LayoutExtension d) (deposit d e ws) (deposit d f ws).
Proof.
  revert e f. induction ws as [|w ws IH]; intros e f H; cbn [deposit].
  - intros z [= <-]. exists f. auto.
  - eapply success_bind; [apply layoutExtension_depositOne; exact H|].
    intros a b Hab. apply IH. exact Hab.
Qed.

Lemma layoutExtension_store d e f a v :
  LayoutExtension d e f ->
  SuccessLe (LayoutExtension d) (store d e a v) (store d f a v).
Proof.
  intro H. destruct a as [l k|l b u|l bs]; cbn [store].
  - destruct (checked l v) as [x| | | |] eqn:C; cbn [next]; try (intros z Z; discriminate).
    intros z [= <-]. eexists. split; [reflexivity|].
    unfold bindFull. apply layoutExtension_bind_same_mask. exact H.
  - destruct (prepare (Within l b u) v) as [ws| | | |] eqn:P; cbn [next];
      try (intros z Z; discriminate).
    apply layoutExtension_deposit. exact H.
  - destruct (prepare (Joined l bs) v) as [ws| | | |] eqn:P; cbn [next];
      try (intros z Z; discriminate).
    apply layoutExtension_deposit. exact H.
Qed.

Lemma layoutExtension_step d s e f :
  LayoutExtension d e f ->
  SuccessLe (LayoutExtension d) (storageStep d s e) (storageStep d s f).
Proof.
  intro H. destruct s as [a v|k v|i|]; cbn [storageStep].
  - apply layoutExtension_store. exact H.
  - intros z [= <-]. eexists. split; [reflexivity|].
    unfold bindFull. apply layoutExtension_bind_same_mask. exact H.
  - intros z [= <-]. eexists. split; [reflexivity|].
    apply layoutExtension_forget. exact H.
  - intros z [= <-]. eexists. split; [reflexivity|].
    apply layoutExtension_fresh. exact H.
Qed.

Theorem layoutExtension_contextual d e f :
  LayoutExtension d e f -> ContextualStorageLe d e f.
Proof.
  intros H ss. revert e f H. induction ss as [|s ss IH]; intros e f H; cbn [storageReplay].
  - intros z [= <-]. exists f. split; [reflexivity|apply (layoutExtension_observe d); exact H].
  - eapply success_bind; [apply layoutExtension_step; exact H|].
    intros a b Hab. apply IH. exact Hab.
Qed.

Definition LayoutWellTypedEnv d (e : PartialEnv) : Prop :=
  forall k v decl l,
    lookup (partialData e) k = Some v ->
    table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d) = Some decl ->
    shapeOf d (symbol_type decl) = Some l ->
    conforms l v = true.

Lemma layoutExtension_of_wellTyped d e f :
  LayoutWellTypedEnv d f ->
  (forall k, match lookup (partialData e) k, lookup (partialData f) k with
    | None, _ => True
    | Some v1, Some v2 => ValueLaneLe v1 (maskAt e k) v2 (maskAt f k)
    | Some _, None => False
    end) ->
  LayoutExtension d e f.
Proof.
  intros W H k. specialize (H k). unfold SlotExtension.
  destruct (lookup (partialData e) k) as [v1|] eqn:E1;
    destruct (lookup (partialData f) k) as [v2|] eqn:E2; auto.
  intros decl l D L. exact (W k v2 decl l E2 D L).
Qed.

Print Assumptions valueLaneLe_observationLe.
Print Assumptions layoutExtension_allocate.
Print Assumptions layoutExtension_depositOne.
Print Assumptions layoutExtension_contextual.
Print Assumptions layoutExtension_of_wellTyped.
