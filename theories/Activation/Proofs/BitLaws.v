From Stdlib Require Import Lia Eqdep_dec Bool List.
Require Import Cyclith.Activation.Exec.SzBits.
Require Import Cyclith.Activation.Spec.Bits Cyclith.Activation.Spec.Claims.
Import ListNotations.
Local Open Scope Z_scope.

Lemma read_back w (x : bits (Z.pos w)) : atWidth w (Build_SzBits w x) = Some x.
Proof.
  unfold atWidth. cbn [szWidth szValue].
  destruct (Pos.eq_dec w w) as [e|ne]; [|contradiction].
  rewrite (UIP_dec Pos.eq_dec e eq_refl). reflexivity.
Qed.

Lemma width_exact : WidthExact.
Proof.
  unfold WidthExact. intros w v x.
  split; [|intros ->; apply read_back].
  destruct v as [k y]. unfold atWidth. cbn [szWidth szValue].
  destruct (Pos.eq_dec k w) as [e|ne]; [destruct e|discriminate].
  cbn. intros E. injection E as ->. reflexivity.
Qed.

Lemma sz_ext a b : szWidth a = szWidth b ->
  Zmod.unsigned (szValue a) = Zmod.unsigned (szValue b) -> a = b.
Proof.
  destruct a as [w x], b as [k y]. cbn [szWidth szValue].
  intros E H. subst k. apply Zmod.unsigned_inj in H. now subst y.
Qed.

Lemma width_mismatch w v : atWidth w v = None <-> szWidth v <> w.
Proof.
  unfold atWidth. destruct (Pos.eq_dec (szWidth v) w); intuition discriminate.
Qed.

Lemma szEqb_spec a b : szEqb a b = true <-> a = b.
Proof.
  unfold szEqb. rewrite andb_true_iff, Pos.eqb_eq, Z.eqb_eq.
  split; [intros [W V]; now apply sz_ext | intros ->; auto].
Qed.

Lemma lane_ext n (x y : bits n) (Hn : 0 <= n) :
  (forall i, 0 <= i < n -> lane x i = lane y i) -> x = y.
Proof.
  intros H. apply Zmod.unsigned_inj, Z.bits_inj. intros i.
  destruct (Z_lt_ge_dec i 0); [now rewrite !Z.testbit_neg_r by lia |].
  destruct (Z_lt_ge_dec i n); [apply H; lia |].
  now rewrite !bits.testbit_high by lia.
Qed.

Lemma lane_of_Z n z i (Hi : 0 <= i < n) :
  lane (bits.of_Z n z) i = Z.testbit z i.
Proof. unfold lane. rewrite bits.unsigned_of_Z. apply Z.mod_pow2_bits_low. lia. Qed.

Lemma resize_low n m s (x : bits n) i (Hi : 0 <= i < m) (H : i < n) :
  lane (resizeBits m s x) i = lane x i.
Proof.
  destruct s; unfold resizeBits, Zmod.firstn; rewrite lane_of_Z by lia.
  - unfold lane. rewrite <- (bits.mod_signed x). now rewrite Z.mod_pow2_bits_low.
  - reflexivity.
Qed.

Lemma resize_high n m s (x : bits n) i (Hn : 0 < n) (Hi : n <= i < m) :
  lane (resizeBits m s x) i = if s then lane x (n - 1) else false.
Proof.
  destruct s; unfold resizeBits, Zmod.firstn; rewrite lane_of_Z by lia.
  - unfold lane. now rewrite bits.testbit_signed_high, bits.testbit_sign by lia.
  - apply bits.testbit_high; lia.
Qed.

Lemma truncate_sign_irrelevant n m (x : bits n) (H : 0 <= m <= n) :
  resizeBits m true x = resizeBits m false x.
Proof.
  apply lane_ext; [lia |]. intros i Hi. now rewrite !resize_low by lia.
Qed.

Lemma resize_same n s (x : bits n) (Hn : 0 <= n) : resizeBits n s x = x.
Proof. apply lane_ext; [assumption |]. intros i Hi. apply resize_low; lia. Qed.

Lemma cat_app h l (hi : bits (Z.pos h)) (lo : bits (Z.pos l)) :
  Zmod.unsigned (catBits hi lo) = Zmod.unsigned (Zmod.app lo hi).
Proof.
  unfold catBits. rewrite bits.unsigned_of_Z, Pos2Z.inj_add, Z.add_comm.
  unfold Zmod.app. rewrite bits.unsigned_of_Z. reflexivity.
Qed.

Lemma cat_lane h l (hi : bits (Z.pos h)) (lo : bits (Z.pos l)) i
    (Hi : 0 <= i < Z.pos (h + l)) :
  lane (catBits hi lo) i =
    if i <? Z.pos l then lane lo i else lane hi (i - Z.pos l).
Proof.
  unfold lane. rewrite cat_app, bits.unsigned_app, Z.lor_spec, Z.shiftl_spec by lia.
  destruct (Z.ltb_spec i (Z.pos l)).
  - now rewrite (Z.testbit_neg_r _ (i - Z.pos l)), orb_false_r by lia.
  - now rewrite (bits.testbit_high lo) by lia.
Qed.

Lemma slice_failure n start w (x : bits n) :
  sliceBits start w x = None <-> start < 0 \/ n < start + Z.pos w.
Proof.
  unfold sliceBits. destruct (Z.leb_spec 0 start), (Z.leb_spec (start + Z.pos w) n);
    cbn [andb]; split; intros; first [reflexivity | discriminate | lia].
Qed.

Lemma slice_exact : SliceExact.
Proof.
  unfold SliceExact. intros n start w x y.
  unfold sliceBits. destruct ((0 <=? start) && (start + Z.pos w <=? n)) eqn:E.
  - rewrite andb_true_iff, !Z.leb_le in E. split.
    + intros H. injection H as <-. split; [tauto |]. split; [tauto |].
      intros i Hi. rewrite lane_of_Z, Z.shiftr_spec, Z.add_comm by lia. reflexivity.
    + intros [_ [_ H]]. f_equal. apply lane_ext; [lia |]. intros i Hi.
      rewrite H, lane_of_Z, Z.shiftr_spec, Z.add_comm by lia. reflexivity.
  - rewrite andb_false_iff, !Z.leb_gt in E. split; [discriminate | intros; lia].
Qed.

Lemma patch_spec w (old mask data : bits w) i (H : 0 <= i < w) :
  lane (patch old mask data) i =
  if lane mask i then lane data i else lane old i.
Proof.
  unfold lane, patch. rewrite bits.unsigned_or, !bits.unsigned_and, Z.lor_spec, !Z.land_spec.
  rewrite bits.unsigned_not, Z.ldiff_spec, Z.ones_spec_low by exact H.
  destruct (Z.testbit (Zmod.unsigned mask) i),
    (Z.testbit (Zmod.unsigned data) i), (Z.testbit (Zmod.unsigned old) i); reflexivity.
Qed.

(* Successive writes keep the last data on overlaps, including when
   the two masks cover different parts of a packed object. *)
Lemma patch_compose n (x m a k b : bits n) (Hn : 0 <= n) :
  patch (patch x m a) k b = patch x (Zmod.or m k) (patch a k b).
Proof.
  apply lane_ext; [assumption |]. intros i Hi. rewrite !patch_spec by lia.
  unfold lane. rewrite bits.unsigned_or, Z.lor_spec.
  destruct (Z.testbit (Zmod.unsigned m) i), (Z.testbit (Zmod.unsigned k) i); reflexivity.
Qed.

Lemma patch_disjoint n (x m a k b : bits n) (Hn : 0 <= n)
    (H : forall i, 0 <= i < n -> lane m i = true -> lane k i = false) :
  patch (patch x m a) k b = patch (patch x k b) m a.
Proof.
  apply lane_ext; [assumption |]. intros i Hi. rewrite !patch_spec by lia.
  destruct (lane m i) eqn:E; [now rewrite (H i Hi E) | reflexivity].
Qed.

Lemma digits_range bs :
  0 <= unsignedDigits bs < 2 ^ Z.of_nat (length bs).
Proof.
  induction bs as [|b bs IH]; [cbn; lia |].
  cbn [unsignedDigits length]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
  destruct b; cbn [Z.b2z]; lia.
Qed.

Lemma digits_lane bs i :
  Z.testbit (unsignedDigits bs) (Z.of_nat i) = nth i bs false.
Proof.
  revert i. induction bs as [|b bs IH]; intros [|i].
  - apply Z.testbit_0_l.
  - apply Z.testbit_0_l.
  - apply Z.testbit_0_r.
  - cbn [unsignedDigits nth]. rewrite Nat2Z.inj_succ, Z.testbit_succ_r by lia. apply IH.
Qed.

Lemma toLSB_length n (x : bits n) : length (toLSB x) = Z.to_nat n.
Proof. unfold toLSB. now rewrite length_map, length_seq. Qed.

Lemma toLSB_nth n (x : bits n) i (Hi : Z.of_nat i < n) :
  nth i (toLSB x) false = lane x (Z.of_nat i).
Proof.
  assert (H : (i < Z.to_nat n)%nat) by lia.
  unfold toLSB. rewrite (nth_indep _ false (lane x (Z.of_nat 0)))
    by (rewrite length_map, length_seq; exact H).
  rewrite (map_nth (fun j => lane x (Z.of_nat j)) _ 0%nat), seq_nth by exact H.
  reflexivity.
Qed.

(* Length equality rules out silent padding or truncation. *)
Lemma digits_exact n (x : bits n) bs (H : Z.of_nat (length bs) = n) :
  toLSB x = bs <-> Zmod.unsigned x = unsignedDigits bs.
Proof.
  split.
  - intros E.
    assert (R : 0 <= unsignedDigits bs < 2 ^ n) by (rewrite <- H; apply digits_range).
    assert (Ex : x = bits.of_Z n (unsignedDigits bs)).
    { apply lane_ext; [lia |]. intros i Hi. rewrite lane_of_Z by lia.
      replace i with (Z.of_nat (Z.to_nat i)) by lia.
      rewrite digits_lane, <- E. symmetry. apply toLSB_nth. lia. }
    rewrite Ex. now apply bits.unsigned_of_Z_small.
  - intros E. apply (nth_ext _ _ false false).
    + rewrite toLSB_length. lia.
    + intros i Hi. rewrite toLSB_length in Hi. rewrite toLSB_nth by lia.
      unfold lane. rewrite E. apply digits_lane.
Qed.

Lemma toLSB_unsigned : ToLSBUnsigned.
Proof.
  unfold ToLSBUnsigned. intros n x Hn.
  assert (E : Z.of_nat (length (toLSB x)) = n) by (rewrite toLSB_length; lia).
  symmetry. now apply (proj1 (digits_exact _ _ _ E)).
Qed.

Lemma toLSB_of_digits n bs (H : Z.of_nat (length bs) = n) :
  toLSB (bits.of_Z n (unsignedDigits bs)) = bs.
Proof.
  apply (proj2 (digits_exact _ _ _ H)). apply bits.unsigned_of_Z_small.
  rewrite <- H. apply digits_range.
Qed.

Lemma last_digit bs (H : (0 < length bs)%nat) :
  last bs false = nth (length bs - 1) bs false.
Proof.
  revert H. induction bs as [|b bs IH]; intros H; [cbn in H; lia |].
  destruct bs as [|c bs]; [reflexivity |].
  specialize (IH ltac:(cbn [length]; lia)).
  replace (length (b :: c :: bs) - 1)%nat with (S (length (c :: bs) - 1))
    by (cbn [length]; lia).
  exact IH.
Qed.

Lemma toLSB_signed : ToLSBSigned.
Proof.
  unfold ToLSBSigned. intros n x Hn.
  unfold signedDigits. rewrite toLSB_unsigned, last_digit by (try rewrite toLSB_length; lia).
  rewrite toLSB_length, toLSB_nth, Z2Nat.id by lia.
  replace (Z.of_nat (Z.to_nat n - 1)) with (n - 1) by lia.
  unfold lane. rewrite bits.testbit_sign by lia.
  assert (H : 0 <= n) by lia.
  destruct (Z.ltb_spec (Zmod.signed x) 0) as [Hs|Hs].
  - symmetry. apply bits.signed_large. apply (proj1 (bits.signed_neg_iff x H)). exact Hs.
  - rewrite Z.sub_0_r. symmetry. apply (proj2 (bits.signed_small_iff x H)).
    apply (proj1 (bits.signed_nonneg_iff x H)). exact Hs.
Qed.

(* The SV source order is reversed only at the LSB-first list boundary. *)
Lemma toLSB_cat : ToLSBCat.
Proof.
  unfold ToLSBCat. intros h l hi lo.
  apply (nth_ext _ _ false false).
  - rewrite length_app, !toLSB_length. lia.
  - intros i Hi. rewrite toLSB_length in Hi. rewrite toLSB_nth, cat_lane by lia.
    destruct (Z.ltb_spec (Z.of_nat i) (Z.pos l)).
    + rewrite app_nth1 by (rewrite toLSB_length; lia). symmetry. apply toLSB_nth. lia.
    + rewrite app_nth2 by (rewrite toLSB_length; lia).
      rewrite toLSB_length, toLSB_nth by lia. f_equal. lia.
Qed.

Lemma sliceBits_zero n (x : bits (Z.pos n)) : sliceBits 0 n x = Some x.
Proof.
  unfold sliceBits. rewrite Z.add_0_l, Z.leb_refl. cbn.
  rewrite Z.leb_refl. f_equal. apply Zmod.to_Z_inj.
  change (Zmod.unsigned (bits.of_Z (Z.pos n) (Zmod.unsigned x)) = Zmod.unsigned x).
  rewrite bits.unsigned_of_Z_small; [reflexivity|apply bits.unsigned_range; lia].
Qed.
