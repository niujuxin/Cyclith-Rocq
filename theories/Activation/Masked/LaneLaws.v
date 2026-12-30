From Stdlib Require Import FMapPositive Lia.
Require Import Cyclith.Activation.Masked.StorageLaws.
Require Import Cyclith.Activation.Masked.Laws.
Require Import Cyclith.Activation.Proofs.RegionLaws.
Require Import Cyclith.Activation.Proofs.Operands Cyclith.Activation.Proofs.StorageLaws.
Import ListNotations.

Definition CanonicalSlot (e : PartialEnv) (k : Slot) :=
  match lookup (partialData e) k with
  | Some v => canonicalValue v (maskAt e k) = v
  | None => True
  end.

Lemma root_store_canonical d e l k v pe :
  store d e (RootAt l k) v = Done pe -> CanonicalSlot pe k.
Proof.
  cbn [store]. destruct (checked l v) as [x| | | |] eqn:C;
    try discriminate.
  intro H; inversion H; subst. unfold CanonicalSlot, bindFull.
  destruct k; unfold CanonicalSlot, bindFull, bindPartial, maskAt, maskEntry;
    cbn [lookup partialData partialMasks localMasks bind own locals];
    repeat rewrite PositiveMap.gss;
    apply canonicalValue_known; apply coversWidth_iff; apply N.land_diag.
Qed.

Theorem store_root_lane d e l k v pe :
 store d e (RootAt l k) v = Done pe ->
 lookup (partialData pe) k = Some v /\ maskAt pe k = fullMask v /\
 (forall j, k <> j -> lookup (partialData pe) j = lookup (partialData e) j /\
                      maskAt pe j = maskAt e j).
Proof.
 cbn [store]. destruct (checked l v) as [x| | | |] eqn:C; cbn [next]; try discriminate.
 apply Cyclith.Activation.Proofs.Operands.checked_done in C.
 destruct C as [-> F]. intros [= <-]. unfold bindFull.
 rewrite bindPartial_data, Cyclith.Activation.Proofs.StorageLaws.lookup_bind,
   maskAt_bind_same. split; [reflexivity|]. split; [reflexivity|].
 intros j D; split; [apply Cyclith.Activation.Proofs.StorageLaws.lookup_other; exact D|].
 now apply maskAt_bind_other.
Qed.

Lemma canonicalValue_width v m : valueWidth (canonicalValue v m) = valueWidth v.
Proof.
 revert v m. fix IH 1. intros [x|xs] m; cbn [canonicalValue valueWidth]; auto.
 assert (G : forall ys off,
 fold_right (fun v n => (valueWidth v+n)%N) 0%N
 ((fix go ys offset := match ys with
 | [] => [] | x::rest => canonicalValue x (N.shiftr m offset) :: go rest (offset+valueWidth x)%N end) ys off) =
 fold_right (fun v n => (valueWidth v+n)%N) 0%N ys).
 { induction ys as [|y ys T]; intro off; cbn; auto. now rewrite IH, T. }
 apply G.
Qed.

Lemma canonicalValue_idempotent v m : canonicalValue (canonicalValue v m) m = canonicalValue v m.
Proof.
 revert v m. fix IH 1. intros [x|xs] m.
 - cbn [canonicalValue]. f_equal. f_equal.
   apply Zmod.unsigned_inj.
   rewrite !bits.unsigned_of_Z.
   cbn [szValue szWidth].
   apply Z.bits_inj; intro i.
   destruct (Z_lt_ge_dec i 0) as [L|L].
   + now rewrite !Z.testbit_neg_r by exact L.
   + destruct (Z_lt_ge_dec i (Z.pos (szWidth x))) as [B|B].
     * rewrite !Z.mod_pow2_bits_low by lia.
       rewrite !Z.land_spec, bits.unsigned_of_Z.
       rewrite Z.mod_pow2_bits_low by lia. rewrite Z.land_spec.
       destruct (Z.testbit (Zmod.unsigned (szValue x)) i),
         (Z.testbit (Z.of_N m) i); reflexivity.
     * rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
 - cbn [canonicalValue]. f_equal.
   assert (G : forall ys off,
    (fix go ys offset := match ys with
    | [] => [] | x::rest => canonicalValue x (N.shiftr m offset) :: go rest (offset+valueWidth x)%N end)
    ((fix go ys offset := match ys with
    | [] => [] | x::rest => canonicalValue x (N.shiftr m offset) :: go rest (offset+valueWidth x)%N end) ys off) off =
    (fix go ys offset := match ys with
    | [] => [] | x::rest => canonicalValue x (N.shiftr m offset) :: go rest (offset+valueWidth x)%N end) ys off).
   { induction ys as [|y ys T]; intro off; cbn; auto.
     rewrite canonicalValue_width, IH, T. reflexivity. }
   apply G.
Qed.

Lemma canonicalValue_leaf path v x m off : leafAt path v = Some x ->
 pathOffset path v = Some off ->
 exists y, leafAt path (canonicalValue v m) = Some y /\
 szWidth y = szWidth x /\
 forall i, (0 <= i < Z.pos (szWidth x))%Z ->
 lane (szValue y) i =
 (lane (szValue x) i && N.testbit m (off + Z.to_N i))%bool.
Proof.
 revert v x m off. induction path as [|j path IH]; intros [x0|xs] x m off L P;
 cbn [leafAt valueAt pathOffset] in *; try discriminate.
 - inversion L; subst x. inversion P; subst off.
   eexists; split; [reflexivity|]. split; [reflexivity|]. intros i B.
   unfold lane; cbn [szValue]. rewrite bits.unsigned_of_Z.
   rewrite Z.mod_pow2_bits_low by lia. rewrite Z.land_spec.
   rewrite Z.testbit_of_N' by lia. now rewrite N.add_0_l.
 - destruct (nth_error xs j) as [z|] eqn:J; [|discriminate].
   destruct (pathOffset path z) as [off0|] eqn:O; [|discriminate].
   injection P as <-.
   set (prefix := fold_right (fun v n => (valueWidth v+n)%N) 0%N (firstn j xs)).
   assert (G : forall ys j off z, nth_error ys j = Some z ->
     nth_error ((fix go ys offset := match ys with
      | [] => [] | x::rest => canonicalValue x (N.shiftr m offset) :: go rest (offset+valueWidth x)%N end) ys off) j =
      Some (canonicalValue z (N.shiftr m
        (off + fold_right (fun v n => (valueWidth v+n)%N) 0%N (firstn j ys))%N))).
   { induction ys as [|y ys T]; intros [|n] off z0 E; cbn in *; try discriminate.
     - injection E as <-. now rewrite N.add_0_r.
     - rewrite (T n (off+valueWidth y)%N z0 E). f_equal. f_equal. f_equal. lia. }
   unfold leafAt in L. cbn [valueAt] in L. rewrite J in L.
   change (leafAt path z = Some x) in L.
   destruct (IH z x (N.shiftr m prefix) off0 L O) as [y [Y [W H]]].
   exists y; split.
   + unfold leafAt. cbn [canonicalValue valueAt]. rewrite (G xs j 0%N z J).
     change (leafAt path (canonicalValue z (N.shiftr m (0+prefix)%N)) = Some y).
     now rewrite N.add_0_l.
   + split; [exact W|]. intros i B. rewrite H by exact B.
     rewrite N.shiftr_spec'. f_equal. f_equal. unfold prefix; lia.
Qed.

Definition lane_slot_dec (k j : Slot) : {k=j}+{k<>j}.
Proof. decide equality; apply symbol_id_eq_dec. Defined.

Definition CanonicalEnv e := forall k, CanonicalSlot e k.

Lemma canonical_bind e k v m : CanonicalEnv e -> canonicalValue v m = v ->
 CanonicalEnv (bindPartial e k v m).
Proof.
 intros C V j. destruct (lane_slot_dec k j) as [->|D].
 - unfold CanonicalSlot. rewrite bindPartial_data, lookup_bind, maskAt_bind_same. exact V.
 - unfold CanonicalSlot. rewrite bindPartial_data, lookup_other by exact D.
   rewrite maskAt_bind_other by exact D. apply C.
Qed.

Lemma allocateSlot_canonical d e k start : CanonicalEnv e ->
 allocateSlot d e k = Done start -> CanonicalEnv start.
Proof.
 intros C. unfold allocateSlot. destruct (lookup (partialData e) k); cbn [next].
 - intros [= <-]; exact C.
 - destruct (table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d)); cbn [require next]; try discriminate.
   destruct (shapeOf d (symbol_type s)); cbn [require next]; try discriminate.
   intros [= <-]. apply canonical_bind; [exact C|].
   assert (G : forall l, canonicalValue (zeroValue l) 0 = zeroValue l).
   { intro l0; induction l0 as [p|r el IH].
     - cbn [zeroValue canonicalValue szValue szWidth]. f_equal. f_equal. apply Zmod.unsigned_inj. rewrite !bits.unsigned_of_Z. cbn. reflexivity.

     - cbn [zeroValue canonicalValue]. f_equal.
       assert (T : forall n off,
        (fix go xs offset := match xs with
        | [] => [] | x::rest => canonicalValue x (N.shiftr 0 offset) :: go rest (offset+valueWidth x)%N end)
        (repeat (zeroValue el) n) off = repeat (zeroValue el) n).
       { induction n; intro off; cbn; auto. rewrite N.shiftr_0_l, IH, IHn. reflexivity. }
       apply T. }
   apply G.
Qed.

Lemma depositOne_canonical d e w pe : CanonicalEnv e ->
 depositOne d e w = Done pe -> CanonicalEnv pe.
Proof.
 intros C. unfold depositOne.
 destruct (allocateSlot d e (slot (leaf (region w)))) as [start| | | |] eqn:A;
 cbn [next]; try discriminate.
 destruct (lookup (partialData start) (slot (leaf (region w)))); cbn [fetch next]; try discriminate.
 destruct (pathOffset (positions (leaf (region w))) v); cbn [require next]; try discriminate.
 destruct (Prepare.depositOne (partialData start) w); cbn [next]; try discriminate.
 destruct (lookup e0 (slot (leaf (region w)))); cbn [fetch next]; try discriminate.
 intros [= <-]. apply canonical_bind; [eapply allocateSlot_canonical; eauto|].
 apply canonicalValue_idempotent.
Qed.

Lemma deposit_canonical d ws e pe : CanonicalEnv e ->
 deposit d e ws = Done pe -> CanonicalEnv pe.
Proof.
 revert e pe. induction ws as [|w ws IH]; intros e pe C; cbn [deposit].
 - intros [= <-]; exact C.
 - destruct (depositOne d e w) as [mid| | | |] eqn:D; cbn [next]; try discriminate.
   apply IH. eapply depositOne_canonical; eauto.
Qed.

Theorem store_canonical d e a v pe : CanonicalEnv e ->
 store d e a v = Done pe -> CanonicalEnv pe.
Proof.
 intros C. destruct a as [l k|l b u|l bs]; cbn [store].
 - destruct (checked l v) as [x| | | |]; cbn [next]; try discriminate.
   intros [= <-]. apply canonical_bind; [exact C|].
   apply canonicalValue_known, coversWidth_iff, N.land_diag.
 - destruct (prepare (Within l b u) v); cbn [next]; try discriminate. now apply deposit_canonical.
 - destruct (prepare (Joined l bs) v); cbn [next]; try discriminate. now apply deposit_canonical.
Qed.

Theorem commitWrites_canonical d ws e pe : CanonicalEnv e ->
 commitWrites d e ws = Done pe -> CanonicalEnv pe.
Proof.
 revert e pe. induction ws as [|[a v] ws IH]; intros e pe C; cbn [commitWrites].
 - intros [= <-]; exact C.
 - destruct (store d e a v) as [mid| | | |] eqn:D; cbn [next]; try discriminate.
   apply IH. eapply store_canonical; eauto.
Qed.

(* A native deposit followed by its exact masked binding operation.  This
   relation is intentionally about successful execution, not Ready or a
   hypothetical full-coverage input.  Allocation is visible in the witness. *)
Definition LaneDeposit d e w pe := exists start old off raw v,
 allocateSlot d e (slot (leaf (region w))) = Done start /\
 lookup (partialData start) (slot (leaf (region w))) = Some old /\
 pathOffset (positions (leaf (region w))) old = Some off /\
 Prepare.depositOne (partialData start) w = Done raw /\
 lookup raw (slot (leaf (region w))) = Some v /\
 Effect (partialData start) [w] raw /\
 let written := N.shiftl (N.ones (N.pos (spanWidth (region w))))
       (off + Z.to_N (startBit (region w))) in
 let m := N.lor (maskAt start (slot (leaf (region w)))) written in
 pe = bindPartial start (slot (leaf (region w))) (canonicalValue v m) m.

Theorem depositOne_lane_exact d e w pe :
 depositOne d e w = Done pe <-> LaneDeposit d e w pe.
Proof.
 unfold depositOne, LaneDeposit. split.
 - destruct (allocateSlot d e (slot (leaf (region w)))) as [start| | | |] eqn:A;
   cbn [next]; try discriminate.
   destruct (lookup (partialData start) (slot (leaf (region w)))) as [old|] eqn:O;
   cbn [fetch next]; try discriminate.
   destruct (pathOffset (positions (leaf (region w))) old) as [off|] eqn:P;
   cbn [require next]; try discriminate.
   destruct (Prepare.depositOne (partialData start) w) as [raw| | | |] eqn:D;
   cbn [next]; try discriminate.
   destruct (lookup raw (slot (leaf (region w)))) as [v|] eqn:V;
   cbn [fetch next]; try discriminate.
   intros [= <-]. exists start,old,off,raw,v. repeat split; auto; try (apply (proj1 (one_effect _ _ _ D))); try (apply (proj2 (one_effect _ _ _ D))).
 - intros [start [old [off [raw [v [A [O [P [D [V [F E]]]]]]]]]]].
   rewrite A; cbn [next]. rewrite O; cbn [fetch next].
   rewrite P; cbn [require next]. rewrite D; cbn [next].
   rewrite V; cbn [fetch next]. now rewrite E.
Qed.

(* Exact masks, not just information monotonicity.  The outside condition
   is a false footprint bit and therefore includes arbitrary holes. *)
Theorem depositOne_mask_lanes d e w pe : depositOne d e w = Done pe ->
 exists start old off raw v written,
 allocateSlot d e (slot (leaf (region w))) = Done start /\
 pathOffset (positions (leaf (region w))) old = Some off /\
 written = N.shiftl (N.ones (N.pos (spanWidth (region w))))
       (off + Z.to_N (startBit (region w))) /\
 Effect (partialData start) [w] raw /\
 (forall i, N.testbit (maskAt pe (slot (leaf (region w)))) i =
   (N.testbit (maskAt start (slot (leaf (region w)))) i || N.testbit written i)%bool) /\
 (forall i, N.testbit written i = true -> N.testbit (maskAt pe (slot (leaf (region w)))) i = true) /\
 (forall i, N.testbit written i = false -> N.testbit (maskAt pe (slot (leaf (region w)))) i =
    N.testbit (maskAt start (slot (leaf (region w)))) i) /\
 lookup (partialData pe) (slot (leaf (region w))) =
   Some (canonicalValue v (N.lor (maskAt start (slot (leaf (region w)))) written)) /\
 (forall j, slot (leaf (region w)) <> j ->
   lookup (partialData pe) j = lookup (partialData start) j /\ maskAt pe j = maskAt start j).
Proof.
 rewrite depositOne_lane_exact.
 intros [start [old [off [raw [v [A [O [P [D [V [F E]]]]]]]]]]].
 cbn zeta in E. subst pe.
 eexists start,old,off,raw,v,_.
 repeat split; auto; try (apply (proj1 (one_effect _ _ _ D))); try (apply (proj2 (one_effect _ _ _ D))).
 - intro i. rewrite maskAt_bind_same. apply N.lor_spec.
 - intros i H. rewrite maskAt_bind_same. now apply written_known.
 - intros i H. rewrite maskAt_bind_same. now apply known_outside_write.
 - rewrite bindPartial_data. apply lookup_bind.
 - rewrite bindPartial_data. now apply lookup_other.
 - now apply maskAt_bind_other.
Qed.

Inductive LaneDeposits d : PartialEnv -> list Piece -> PartialEnv -> Prop :=
| LaneDeposits_nil : forall e, LaneDeposits d e [] e
| LaneDeposits_cons : forall e w rest mid pe,
    LaneDeposit d e w mid -> LaneDeposits d mid rest pe ->
    LaneDeposits d e (w::rest) pe.

Lemma deposit_lane_exact d ws e pe :
 deposit d e ws = Done pe <-> LaneDeposits d e ws pe.
Proof.
 revert e pe. induction ws as [|w ws IH]; intros e pe; cbn [deposit].
 - split; [intros [= <-]; constructor|intro H; inversion H; reflexivity].
 - rewrite next_done. split.
   + intros [mid [D R]]. econstructor; [apply depositOne_lane_exact; exact D|].
     now apply IH.
   + intro H; inversion H; subst. eexists; split;
     [apply depositOne_lane_exact; eassumption|now apply IH].
Qed.

Definition LaneStore d e a v pe := match a with
| RootAt l k => ValueFits l v /\ pe = bindFull e k v
| _ => exists ws, Placement a v ws /\ LaneDeposits d e ws pe
end.

Theorem store_lane_exact d e a v pe :
 store d e a v = Done pe <-> LaneStore d e a v pe.
Proof.
 destruct a as [l k|l b u|l bs]; cbn [store LaneStore]; rewrite next_done.
 - split.
   + intros [x [C [= <-]]]. apply checked_done in C. destruct C as [-> F]; auto.
   + intros [F ->]. exists v; split; [apply checked_done; auto|reflexivity].
 - split.
   + intros [ws [P D]]. exists ws; split; [now apply placement_exact|now apply deposit_lane_exact].
   + intros [ws [P D]]. exists ws; split; [now apply placement_exact|now apply deposit_lane_exact].
 - split.
   + intros [ws [P D]]. exists ws; split; [now apply placement_exact|now apply deposit_lane_exact].
   + intros [ws [P D]]. exists ws; split; [now apply placement_exact|now apply deposit_lane_exact].
Qed.

Inductive LaneCommits d : PartialEnv -> Writes -> PartialEnv -> Prop :=
| LaneCommits_nil : forall e, LaneCommits d e [] e
| LaneCommits_cons : forall e a v rest mid pe,
    LaneStore d e a v mid -> LaneCommits d mid rest pe ->
    LaneCommits d e ((a,v)::rest) pe.

Theorem commitWrites_lane_exact d ws e pe :
 commitWrites d e ws = Done pe <-> LaneCommits d e ws pe.
Proof.
 revert e pe. induction ws as [|[a v] ws IH]; intros e pe; cbn [commitWrites].
 - split; [intros [= <-]; constructor|intro H; inversion H; reflexivity].
 - rewrite next_done. split.
   + intros [mid [D R]]. econstructor; [apply store_lane_exact; exact D|]. now apply IH.
   + intro H; inversion H; subst. eexists; split;
     [apply store_lane_exact; eassumption|now apply IH].
Qed.

Lemma allocateSlot_other d e k start j : allocateSlot d e k = Done start -> k <> j ->
 lookup (partialData start) j = lookup (partialData e) j /\ maskAt start j = maskAt e j.
Proof.
 unfold allocateSlot. destruct (lookup (partialData e) k); cbn [next].
 - intros [= <-] H; auto.
 - destruct (table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d)); cbn [require next]; try discriminate.
   destruct (shapeOf d (symbol_type s)); cbn [require next]; try discriminate.
   intros [= <-] H; split; [rewrite bindPartial_data; now apply lookup_other|now apply maskAt_bind_other].
Qed.

Lemma depositOne_other d e w pe j : depositOne d e w = Done pe ->
 slot (leaf (region w)) <> j ->
 lookup (partialData pe) j = lookup (partialData e) j /\ maskAt pe j = maskAt e j.
Proof.
 rewrite depositOne_lane_exact.
 intros [start [old [off [raw [v [A [O [P [D [V [F E]]]]]]]]]]] J.
 cbn zeta in E; subst pe. destruct (allocateSlot_other _ _ _ _ _ A J) as [L M].
 rewrite bindPartial_data, lookup_other, maskAt_bind_other by exact J. auto.
Qed.

Lemma deposit_other d ws e pe j : deposit d e ws = Done pe ->
 (forall w, In w ws -> slot (leaf (region w)) <> j) ->
 lookup (partialData pe) j = lookup (partialData e) j /\ maskAt pe j = maskAt e j.
Proof.
 revert e pe. induction ws as [|w ws IH]; intros e pe D N.
 - cbn [deposit] in D; injection D as <-; auto.
 - cbn [deposit] in D; apply next_done in D as [mid [D R]].
   destruct (depositOne_other _ _ _ _ _ D (N w (or_introl eq_refl))) as [L M].
   destruct (IH mid pe R ltac:(intros u U; apply N; now right)) as [L' M'].
   split; congruence.
Qed.

(* A footprint condition on the actual prepared pieces, including Joined
   destinations. It makes no completeness assumption about the input. *)
Definition StoreAvoids a v j := match a with
| RootAt _ k => k <> j
| _ => forall ws, prepare a v = Done ws ->
       forall w, In w ws -> slot (leaf (region w)) <> j
end.

Theorem store_untouched_slot d e a v pe j : store d e a v = Done pe ->
 StoreAvoids a v j ->
 lookup (partialData pe) j = lookup (partialData e) j /\ maskAt pe j = maskAt e j.
Proof.
 destruct a as [l k|l b u|l bs]; cbn [store StoreAvoids].
 - destruct (checked l v) as [x| | | |]; cbn [next]; try discriminate.
   intros [= <-] J; unfold bindFull. rewrite bindPartial_data, lookup_other,
     maskAt_bind_other by exact J. auto.
 - destruct (prepare (Within l b u) v) as [ws| | | |] eqn:P; cbn [next]; try discriminate.
   intros D A. eapply deposit_other; [exact D|now apply (A ws)].
 - destruct (prepare (Joined l bs) v) as [ws| | | |] eqn:P; cbn [next]; try discriminate.
   intros D A. eapply deposit_other; [exact D|now apply (A ws)].
Qed.

Theorem commitWrites_untouched_slot d ws e pe j :
 commitWrites d e ws = Done pe ->
 (forall a v, In (a,v) ws -> StoreAvoids a v j) ->
 lookup (partialData pe) j = lookup (partialData e) j /\ maskAt pe j = maskAt e j.
Proof.
 revert e pe. induction ws as [|[a v] ws IH]; intros e pe D N.
 - cbn [commitWrites] in D; injection D as <-; auto.
 - cbn [commitWrites] in D; apply next_done in D as [mid [D R]].
   destruct (store_untouched_slot _ _ _ _ _ _ D (N a v (or_introl eq_refl))) as [L M].
   destruct (IH mid pe R ltac:(intros b x B; apply N; now right)) as [L' M'].
   split; congruence.
Qed.

Lemma canonicalValue_pathOffset path v m :
 pathOffset path (canonicalValue v m) = pathOffset path v.
Proof.
 revert v m. induction path as [|j path IH]; intros [x|xs] m; cbn [pathOffset canonicalValue]; auto.
 set (go := fix go ys offset := match ys with
    | [] => [] | x::rest => canonicalValue x (N.shiftr m offset) :: go rest (offset+valueWidth x)%N end).
 assert (W : forall ys n off,
 fold_right (fun v n => (valueWidth v+n)%N) 0%N (firstn n (go ys off)) =
 fold_right (fun v n => (valueWidth v+n)%N) 0%N (firstn n ys)).
 { induction ys as [|y ys T]; intros [|n] off; cbn [go firstn fold_right]; auto.
   now rewrite canonicalValue_width,T. }
 assert (G : forall ys n off,
 match nth_error (go ys off) n with
 | Some z => pathOffset path z | None => None end =
 match nth_error ys n with
 | Some z => pathOffset path z | None => None end).
 { induction ys as [|y ys T]; intros [|n] off; cbn [go nth_error]; auto. }
 change (match nth_error (go xs 0%N) j with
 | Some z => option_map (fun n =>
   (fold_right (fun v n => (valueWidth v+n)%N) 0%N (firstn j (go xs 0%N))+n)%N) (pathOffset path z)
 | None => None end = match nth_error xs j with
 | Some z => option_map (fun n => (fold_right (fun v n => (valueWidth v+n)%N) 0%N (firstn j xs)+n)%N) (pathOffset path z)
 | None => None end).
 rewrite W. pose proof (G xs j 0%N) as H.
 destruct (nth_error (go xs 0%N) j), (nth_error xs j); cbn in H |- *;
   try rewrite H; try reflexivity.
 - now rewrite <- H.
Qed.

Lemma canonical_bind_readLane e k v m a i x off : slot a = k ->
 leafAt (positions a) v = Some x -> pathOffset (positions a) v = Some off ->
 (0 <= i < Z.pos (szWidth x))%Z ->
 readLane (partialData (bindPartial e k (canonicalValue v m) m)) a i =
 Some (lane (szValue x) i && N.testbit m (off+Z.to_N i))%bool.
Proof.
 intros K L P B.
 destruct (canonicalValue_leaf (positions a) v x m off L P) as [y [Y [W H]]].
 unfold readLane, readLeaf. rewrite bindPartial_data, K, lookup_bind, Y.
 rewrite (proj2 (Z.leb_le 0 i) ltac:(lia)),
   (proj2 (Z.ltb_lt i (Z.pos (szWidth y))) ltac:(lia)).
 cbn. now rewrite H by exact B.
Qed.

(* Payload and mask are observed separately: even an unknown zero payload
   does not establish knowledge.  Conversely, a set final mask bit lets
   the native payload law pass through canonicalization unchanged. *)
Theorem depositOne_payload_lane d e w pe : depositOne d e w = Done pe ->
 exists start old off raw v m,
 allocateSlot d e (slot (leaf (region w))) = Done start /\
 lookup raw (slot (leaf (region w))) = Some v /\
 Effect (partialData start) [w] raw /\
 m = N.lor (maskAt start (slot (leaf (region w))))
   (N.shiftl (N.ones (N.pos (spanWidth (region w))))
     (off + Z.to_N (startBit (region w)))) /\
 pathOffset (positions (leaf (region w))) old = Some off /\
 (forall a i x pos, slot a = slot (leaf (region w)) ->
   leafAt (positions a) v = Some x -> pathOffset (positions a) v = Some pos ->
   (0 <= i < Z.pos (szWidth x))%Z ->
   readLane (partialData pe) a i =
     Some (lane (szValue x) i && N.testbit m (pos+Z.to_N i))%bool) /\
 (forall a i x pos, slot a = slot (leaf (region w)) ->
   leafAt (positions a) v = Some x -> pathOffset (positions a) v = Some pos ->
   (0 <= i < Z.pos (szWidth x))%Z ->
   N.testbit m (pos+Z.to_N i) = true ->
   readLane (partialData pe) a i = readLane raw a i).
Proof.
 rewrite depositOne_lane_exact.
 intros [start [old [off [raw [v [A [O [P [D [V [F E]]]]]]]]]]].
 cbn zeta in E. subst pe.
 eexists start,old,off,raw,v,_. split; [exact A|]. split; [exact V|].
 split; [exact F|]. split; [reflexivity|]. split; [exact P|]. split.
 - intros; eapply canonical_bind_readLane; eauto.
 - intros a i x pos K L Q B M. rewrite (canonical_bind_readLane _ _ _ _ _ _ _ _ K L Q B), M.
   rewrite Bool.andb_true_r. unfold readLane, readLeaf. rewrite K,V,L.
   rewrite (proj2 (Z.leb_le 0 i) ltac:(lia)),
     (proj2 (Z.ltb_lt i (Z.pos (szWidth x))) ltac:(lia)). reflexivity.
Qed.

Lemma replaceLeaf_pathOffset path y v v' : replaceLeaf path y v = Some v' ->
 pathOffset path v' = pathOffset path v.
Proof.
 revert v v'. induction path as [|j path IH]; intros [x|xs] v' R;
 cbn [replaceLeaf] in R; try discriminate.
 - destruct (Pos.eq_dec _ _); [|discriminate]. injection R as <-; reflexivity.
 - destruct (nth_error xs j) as [z|] eqn:J; [|discriminate].
   destruct (replaceLeaf path y z) as [z'|] eqn:T; [|discriminate].
   injection R as <-. cbn [pathOffset].
   assert (G : forall (ys : list Value) n x z, nth_error ys n = Some x ->
     nth_error (setNth n z ys) n = Some z /\ firstn n (setNth n z ys) = firstn n ys).
   { induction ys as [|a ys Q]; intros [|n] x0 z0 E; cbn in *; try discriminate; auto.
     destruct (Q n x0 z0 E) as [U V]; now rewrite U,V. }
   destruct (G xs j z z' J) as [U V]. rewrite U,J,V,(IH z z' T). reflexivity.
Qed.

Lemma deposited_pathOffset e w raw old off v :
 Prepare.depositOne e w = Done raw -> lookup e (slot (leaf (region w))) = Some old ->
 pathOffset (positions (leaf (region w))) old = Some off ->
 lookup raw (slot (leaf (region w))) = Some v ->
 pathOffset (positions (leaf (region w))) v = Some off.
Proof.
 intros D O P V. apply deposited in D. destruct D as [x [X [W [B [U R]]]]].
 unfold writeLeaf in R; rewrite O in R.
 destruct (replaceLeaf _ _ old) as [new|] eqn:T; cbn [option_map] in R; [|discriminate].
 injection R as <-. rewrite lookup_bind in V. injection V as <-.
 now rewrite (replaceLeaf_pathOffset _ _ _ _ T).
Qed.

Lemma written_interval_known off lo n i :
 (0 <= lo)%Z -> (lo <= i < lo+Z.pos n)%Z ->
 N.testbit (N.shiftl (N.ones (N.pos n)) (off+Z.to_N lo)) (off+Z.to_N i) = true.
Proof.
 intros B I. rewrite N.shiftl_spec_high' by lia.
 apply N.ones_spec_low. lia.
Qed.

Theorem depositOne_assigned_known d e w pe : depositOne d e w = Done pe ->
 forall i, Covers (region w) (leaf (region w)) i ->
 observePartial pe (leaf (region w)) i =
   Some (lane (szValue (payload w)) (i-startBit (region w))).
Proof.
 rewrite depositOne_lane_exact.
 intros [start [old [off [raw [v [A [O [P [D [V [F E]]]]]]]]]]] i C.
 pose proof D as D0. apply deposited in D.
 destruct D as [x [X [W [B [U R]]]]].
 pose proof (writeLeaf_same _ _ _ _ R) as L.
 unfold readLeaf in L. rewrite V in L.
 pose proof (deposited_pathOffset _ _ _ _ _ _ D0 O P V) as Q.
 assert (I : (0 <= i < Z.pos (szWidth (insertBits x (startBit (region w)) (payload w))))%Z).
 { change (0 <= i < Z.pos (szWidth x))%Z. unfold Covers, bitLimit in C; unfold bitLimit in U; lia. }
 set (m := N.lor (maskAt start (slot (leaf (region w))))
    (N.shiftl (N.ones (N.pos (spanWidth (region w)))) (off+Z.to_N (startBit (region w))))).
 assert (M : N.testbit m (off+Z.to_N i) = true).
 { apply written_known. apply written_interval_known; [exact B|].
   unfold Covers, bitLimit in C; tauto. }
 cbn zeta in E. change (pe = bindPartial start (slot (leaf (region w))) (canonicalValue v m) m) in E.
 subst pe.
 destruct (canonicalValue_leaf _ _ _ m _ L Q) as [y [Y [WY HY]]].
 unfold observePartial. rewrite bindPartial_data, lookup_bind, maskAt_bind_same.
 rewrite canonicalValue_pathOffset,Q,Y,M.
 rewrite (proj2 (Z.leb_le 0 i) ltac:(lia)),
   (proj2 (Z.ltb_lt i (Z.pos (szWidth y))) ltac:(lia)). cbn.
 rewrite HY by exact I. rewrite M, Bool.andb_true_r.
 destruct F as [Hit Keep]. specialize (Hit w (leaf (region w)) i (or_introl eq_refl) C).
 unfold readLane in Hit. unfold readLeaf in Hit. rewrite V,L in Hit.
 rewrite (proj2 (Z.leb_le 0 i) ltac:(lia)),
   (proj2 (Z.ltb_lt i (Z.pos (szWidth (insertBits x (startBit (region w)) (payload w))))) ltac:(lia)) in Hit.
 exact Hit.
Qed.

Lemma written_interval_false off lo n i :
 (0 <= lo)%Z -> (0 <= i)%Z -> ~ (lo <= i < lo+Z.pos n)%Z ->
 N.testbit (N.shiftl (N.ones (N.pos n)) (off+Z.to_N lo)) (off+Z.to_N i) = false.
Proof.
 intros B I H. destruct (Z_lt_ge_dec i lo) as [L|L].
 - apply N.shiftl_spec_low; lia.
 - rewrite N.shiftl_spec_high' by lia. apply N.ones_spec_high. lia.
Qed.

Theorem depositOne_untouched_lanes d e w pe : CanonicalEnv e ->
 depositOne d e w = Done pe ->
 exists start old off x,
 allocateSlot d e (slot (leaf (region w))) = Done start /\
 lookup (partialData start) (slot (leaf (region w))) = Some old /\
 pathOffset (positions (leaf (region w))) old = Some off /\
 leafAt (positions (leaf (region w))) old = Some x /\
 forall i, (0 <= i < Z.pos (szWidth x))%Z ->
 ~ Covers (region w) (leaf (region w)) i ->
 readLane (partialData pe) (leaf (region w)) i = readLane (partialData start) (leaf (region w)) i /\
 N.testbit (maskAt pe (slot (leaf (region w)))) (off+Z.to_N i) =
   N.testbit (maskAt start (slot (leaf (region w)))) (off+Z.to_N i) /\
 observePartial pe (leaf (region w)) i = observePartial start (leaf (region w)) i.
Proof.
 intros CE D. apply depositOne_lane_exact in D.
 destruct D as [start [old [off [raw [v [A [O [P [D [V [F E]]]]]]]]]]].
 pose proof (allocateSlot_canonical _ _ _ _ CE A) as CS.
 pose proof D as D0. apply deposited in D.
 destruct D as [x [X [W [B [U R]]]]].
 unfold readLeaf in X. rewrite O in X.
 pose proof (writeLeaf_same _ _ _ _ R) as L.
 unfold readLeaf in L. rewrite V in L.
 pose proof (deposited_pathOffset _ _ _ _ _ _ D0 O P V) as Q.
 exists start,old,off,x. split; [exact A|]. split; [exact O|].
 split; [exact P|]. split; [exact X|]. intros i I Not.
 set (written := N.shiftl (N.ones (N.pos (spanWidth (region w)))) (off+Z.to_N (startBit (region w)))).
 set (m := N.lor (maskAt start (slot (leaf (region w)))) written).
 assert (Z : N.testbit written (off+Z.to_N i) = false).
 { apply written_interval_false; [exact B|lia|]. intro H; apply Not.
   unfold Covers, bitLimit; auto. }
 assert (M : N.testbit m (off+Z.to_N i) = N.testbit (maskAt start (slot (leaf (region w)))) (off+Z.to_N i)).
 { apply known_outside_write; exact Z. }
 cbn zeta in E. change (pe = bindPartial start (slot (leaf (region w))) (canonicalValue v m) m) in E.
 subst pe.
 destruct (canonicalValue_leaf _ _ _ m _ L Q) as [y [Y [WY HY]]].
 assert (IB : (0 <= i < Z.pos (szWidth (insertBits x (startBit (region w)) (payload w))))%Z).
 { exact I. }
 assert (Raw : lane (szValue (insertBits x (startBit (region w)) (payload w))) i = lane (szValue x) i).
 { destruct F as [Hit Keep]. specialize (Keep (leaf (region w)) i).
   assert (K : forall u, In u [w] -> ~ Covers (region u) (leaf (region w)) i).
   { intros u [<-|[]]; exact Not. }
   specialize (Keep K). unfold readLane,readLeaf in Keep. rewrite V,L,O,X in Keep.
   rewrite (proj2 (Z.leb_le 0 i) ltac:(lia)),
    (proj2 (Z.ltb_lt i (Z.pos (szWidth x))) ltac:(lia)),
    (proj2 (Z.ltb_lt i (Z.pos (szWidth (insertBits x (startBit (region w)) (payload w))))) ltac:(lia)) in Keep.
   now injection Keep. }
 assert (Can : lane (szValue x) i && N.testbit (maskAt start (slot (leaf (region w)))) (off+Z.to_N i) = lane (szValue x) i).
 { specialize (CS (slot (leaf (region w)))). unfold CanonicalSlot in CS. rewrite O in CS.
   destruct (canonicalValue_leaf _ _ _ (maskAt start (slot (leaf (region w)))) _ X P) as [z [ZL [ZW ZH]]].
   rewrite CS,X in ZL. injection ZL as <-. symmetry; now apply ZH. }
 assert (Payload : lane (szValue y) i = lane (szValue x) i).
 { rewrite HY by exact IB. now rewrite Raw,M,Can. }
 split.
 - unfold readLane,readLeaf. rewrite bindPartial_data,lookup_bind,Y,O,X.
   rewrite (proj2 (Z.leb_le 0 i) ltac:(lia)),
     (proj2 (Z.ltb_lt i (Z.pos (szWidth y))) ltac:(lia)),
     (proj2 (Z.ltb_lt i (Z.pos (szWidth x))) ltac:(lia)). now rewrite Payload.
 - split; [now rewrite maskAt_bind_same|].
   unfold observePartial. rewrite bindPartial_data,lookup_bind,maskAt_bind_same.
   rewrite canonicalValue_pathOffset,Q,Y,O,P,X,M,Payload.
   rewrite (proj2 (Z.leb_le 0 i) ltac:(lia)),
     (proj2 (Z.ltb_lt i (Z.pos (szWidth y))) ltac:(lia)),
     (proj2 (Z.ltb_lt i (Z.pos (szWidth x))) ltac:(lia)). reflexivity.
Qed.

(* Successful stores expose the actual piece sequence, each with the native
   lane effect and exact masks.  This includes Joined and array writes. *)
Theorem store_deposited_lanes d e a v pe :
 store d e a v = Done pe ->
 match a with
 | RootAt l k => lookup (partialData pe) k = Some v /\
     maskAt pe k = fullMask v /\ CanonicalSlot pe k
 | _ => exists ws, Placement a v ws /\ LaneDeposits d e ws pe
 end.
Proof.
 intro D. destruct a as [l k|l b u|l bs].
 - destruct (store_root_lane _ _ _ _ _ _ D) as [L [M J]].
   split; [exact L|]. split; [exact M|]. now apply (root_store_canonical d e l k v pe).
 - now apply store_lane_exact in D.
 - now apply store_lane_exact in D.
Qed.

(* Commits are chronological, not separate: later writes may overwrite
   earlier assigned lanes.  The trace records the precise state in which
   each actual assignment happens, without assuming non-overlap. *)
Theorem commitWrites_lanes_closed d ws e pe : CanonicalEnv e ->
 commitWrites d e ws = Done pe ->
 LaneCommits d e ws pe /\ CanonicalEnv pe /\
 (forall j, (forall a v, In (a,v) ws -> StoreAvoids a v j) ->
   lookup (partialData pe) j = lookup (partialData e) j /\ maskAt pe j = maskAt e j).
Proof.
 intros C D. split; [now apply commitWrites_lane_exact|]. split.
 - eapply commitWrites_canonical; eauto.
 - intros j A; eapply commitWrites_untouched_slot; eauto.
Qed.

Lemma LaneDeposits_states_canonical d e ws pe : CanonicalEnv e ->
 LaneDeposits d e ws pe -> CanonicalEnv pe.
Proof.
 intros C T. apply deposit_lane_exact in T. eapply deposit_canonical; eauto.
Qed.

Theorem LaneCommits_step_laws d e a v rest pe : CanonicalEnv e ->
 LaneCommits d e ((a,v)::rest) pe -> exists mid,
 store d e a v = Done mid /\ CanonicalEnv mid /\ LaneCommits d mid rest pe /\
 (forall j, StoreAvoids a v j -> lookup (partialData mid) j = lookup (partialData e) j /\
   maskAt mid j = maskAt e j).
Proof.
 intros C T. inversion T; subst.
 match goal with H : LaneStore _ _ _ _ ?mid |- _ =>
  apply store_lane_exact in H; exists mid; split; [exact H|]; split;
  [eapply store_canonical; eauto|]; split; [assumption|];
  intros j A; eapply store_untouched_slot; eauto
 end.
Qed.

Theorem LaneDeposits_step_laws d e w rest pe : CanonicalEnv e ->
 LaneDeposits d e (w::rest) pe -> exists mid,
 depositOne d e w = Done mid /\ CanonicalEnv mid /\ LaneDeposits d mid rest pe /\
 (forall i, Covers (region w) (leaf (region w)) i ->
  observePartial mid (leaf (region w)) i =
   Some (lane (szValue (payload w)) (i-startBit (region w)))).
Proof.
 intros C T. inversion T; subst.
 match goal with H : LaneDeposit _ _ _ ?mid |- _ =>
  apply depositOne_lane_exact in H; exists mid; split; [exact H|]; split;
  [eapply depositOne_canonical; eauto|]; split; [assumption|];
  eapply depositOne_assigned_known; eauto
 end.
Qed.

Print Assumptions store_canonical.
Print Assumptions commitWrites_lanes_closed.
Print Assumptions depositOne_assigned_known.
Print Assumptions depositOne_untouched_lanes.
Print Assumptions depositOne_mask_lanes.
