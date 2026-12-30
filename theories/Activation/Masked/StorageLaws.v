From Stdlib Require Import Lia FMapPositive FMapFacts OrderedTypeEx.
Require Export Cyclith.Activation.Masked.Storage.
Require Import Cyclith.Activation.Proofs.StorageLaws.
Import ListNotations.

Definition FullKnownEnv e := forall k v, lookup (partialData e) k = Some v ->
 N.eqb (N.land (maskAt e k) (fullMask v)) (fullMask v) = true.
Definition ExactFullEnv e := forall k v, lookup (partialData e) k = Some v ->
 maskAt e k = fullMask v.
Lemma fullEnv_fullKnown e : FullKnownEnv (fullEnv e).
Proof. intros k v H; rewrite (fullEnv_mask e k v H), N.land_diag, N.eqb_refl; reflexivity. Qed.
Lemma fullEnv_exact e : ExactFullEnv (fullEnv e).
Proof. intros k v H; now apply fullEnv_mask. Qed.
Lemma exact_full_known e : ExactFullEnv e -> FullKnownEnv e.
Proof. intros H k v K; rewrite (H k v K), N.land_diag, N.eqb_refl; reflexivity. Qed.

(* Fullness ignores high mask bits outside the stored object. *)
Definition FullCoverageEnv e := forall k v,
 lookup (partialData e) k = Some v ->
 N.land (maskAt e k) (fullMask v) = fullMask v.
Lemma fullCoverage_fullKnown e : FullCoverageEnv e <-> FullKnownEnv e.
Proof.
 split; intros H k v E; specialize (H k v E).
 - now apply N.eqb_eq.
 - now apply N.eqb_eq in H.
Qed.
Definition CoversWidth (m n : N) := forall i, (i < n)%N -> N.testbit m i = true.
Lemma coversWidth_iff m n : CoversWidth m n <-> N.land m (N.ones n) = N.ones n.
Proof.
 split.
 - intros H; apply N.bits_inj; intro i; rewrite N.land_spec.
   destruct (N.lt_ge_cases i n) as [L|L].
   + rewrite N.ones_spec_low by exact L. now rewrite H.
   + rewrite N.ones_spec_high by exact L. apply Bool.andb_false_r.
 - intros H i L. pose proof (f_equal (fun x => N.testbit x i) H) as E.
   cbn beta in E. rewrite N.land_spec, N.ones_spec_low in E by exact L.
   now rewrite Bool.andb_true_r in E.
Qed.
Lemma coversWidth_lor m n w : CoversWidth m n -> CoversWidth (N.lor m w) n.
Proof. intros H i L; rewrite N.lor_spec, H by exact L; reflexivity. Qed.
Lemma coversWidth_shift m n off len : CoversWidth m n ->
 (off + len <= n)%N -> CoversWidth (N.shiftr m off) len.
Proof. intros H B i L; rewrite N.shiftr_spec'; apply H; lia. Qed.

Lemma canonicalValue_known v m : CoversWidth m (valueWidth v) -> canonicalValue v m = v.
Proof.
 revert v m. fix IH 1. intros [x|xs] m H.
 - cbn [canonicalValue].
   assert (E : Z.land (Zmod.unsigned (szValue x)) (Z.of_N m) = Zmod.unsigned (szValue x)).
   { apply Z.bits_inj; intro i. rewrite Z.land_spec.
     destruct (Z_lt_ge_dec i 0) as [L|L].
     - rewrite Z.testbit_neg_r by exact L. reflexivity.
     - destruct (Z_lt_ge_dec i (Z.pos (szWidth x))) as [B|B].
       + rewrite Z.testbit_of_N' by lia.
         rewrite H; [apply Bool.andb_true_r|cbn [valueWidth]; lia].
       + assert (F : Z.testbit (Zmod.unsigned (szValue x)) i = false).
         { pose proof (bits.unsigned_range (szValue x) ltac:(lia)) as R.
           apply Z.bits_above_log2; [lia|].
           assert (Z.log2 (Zmod.unsigned (szValue x)) < Z.pos (szWidth x))%Z.
           { destruct (Z.eq_dec (Zmod.unsigned (szValue x)) 0) as [->|D];
             [cbn; lia|apply Z.log2_lt_pow2; lia]. }
           lia. }
         now rewrite F. }
   rewrite E. assert (F : bits.of_Z (Z.pos (szWidth x)) (Zmod.unsigned (szValue x)) = szValue x).
   { apply Zmod.unsigned_inj. apply bits.unsigned_of_Z_small.
     apply bits.unsigned_range; lia. }
   rewrite F. now destruct x.
 - cbn [canonicalValue]. f_equal.
   assert (G : forall ys off, (off + fold_right (fun v n => (valueWidth v+n)%N) 0%N ys <= valueWidth (VArray xs))%N ->
     (fix go ys offset := match ys with
       | [] => [] | x::rest => canonicalValue x (N.shiftr m offset) :: go rest (offset+valueWidth x)%N end) ys off = ys).
   { induction ys as [|y ys T]; intros off B; cbn; [reflexivity|].
     rewrite IH.
     - rewrite T; [reflexivity|change (off + (valueWidth y + fold_right (fun v n => (valueWidth v+n)%N) 0%N ys) <= valueWidth (VArray xs))%N in B; lia].
     - eapply coversWidth_shift; [exact H|change (off + (valueWidth y + fold_right (fun v n => (valueWidth v+n)%N) 0%N ys) <= valueWidth (VArray xs))%N in B; lia]. }
   apply G; cbn; lia.
Qed.
Lemma fullKnown_fullEnv e : FullCoverageEnv (fullEnv e).
Proof. intros k v H; rewrite (fullEnv_mask e k v H); apply N.land_diag. Qed.
Lemma bindPartial_data e k v m : partialData (bindPartial e k v m) = bind (partialData e) k v.
Proof. destruct k; reflexivity. Qed.
Lemma maskAt_bind_same e k v m : maskAt (bindPartial e k v m) k = m.
Proof.
 unfold maskAt; rewrite bindPartial_data, lookup_bind.
 destruct k; unfold maskEntry, bindPartial; cbn [partialMasks localMasks]; now rewrite PositiveMap.gss.
Qed.
Lemma maskAt_bind_other e k j v m : k <> j ->
 maskAt (bindPartial e k v m) j = maskAt e j.
Proof.
 intro D; unfold maskAt; rewrite bindPartial_data, lookup_other by exact D.
 destruct k as [s|s], j as [t|t]; unfold maskEntry, bindPartial; cbn [partialMasks localMasks]; try reflexivity;
 (rewrite PositiveMap.gso; [reflexivity|intro E; apply symbolKey_inj in E; congruence]).
Qed.
Lemma fullKnown_bind e k v m : FullCoverageEnv e -> CoversWidth m (valueWidth v) ->
 FullCoverageEnv (bindPartial e k v m).
Proof.
 intros H M j x E. rewrite bindPartial_data in E.
 destruct j as [s|s], k as [t|t];
 try (destruct (symbol_id_eq_dec s t) as [->|D]);
 try (rewrite lookup_bind in E; injection E as <-; rewrite maskAt_bind_same;
      apply coversWidth_iff; exact M);
 rewrite lookup_other in E by congruence;
 rewrite maskAt_bind_other by congruence; now apply H.
Qed.
Lemma fullKnown_bindFull e k v : FullCoverageEnv e -> FullCoverageEnv (bindFull e k v).
Proof. intro H; apply fullKnown_bind; [exact H|apply coversWidth_iff; apply N.land_diag]. Qed.
Lemma partialLookup_known e k : FullCoverageEnv e ->
 (take p <- fetch (partialLookup e k); demand p) = fetch (lookup (partialData e) k).
Proof.
 intros H; unfold partialLookup; destruct (lookup (partialData e) k) as [v|] eqn:E; cbn; auto.
 change (demand (mkPartialValue v (maskAt e k)) = Done v).
 unfold demand, fullyKnown; cbn [knownMask partialPayload]. rewrite (H k v E), N.eqb_refl; reflexivity.
Qed.
Theorem readPartial_known_agreement e k : FullCoverageEnv e ->
 readPartial e k = fetch (lookup (partialData e) k).
Proof. apply partialLookup_known. Qed.

Lemma leafAt_pathOffset path v x : leafAt path v = Some x ->
 exists off, pathOffset path v = Some off.
Proof.
 unfold leafAt; revert v. induction path as [|i path IH]; intros [y|ys] H;
 cbn [valueAt] in H; cbn [pathOffset]; try discriminate; eauto.
 destruct (nth_error ys i) as [z|]; [|discriminate].
 destruct (IH z H) as [off ->]. cbn. eexists; reflexivity.
Qed.
Lemma setNth_valueWidth i xs x y : nth_error xs i = Some x -> valueWidth y = valueWidth x ->
 fold_right (fun v n => (valueWidth v+n)%N) 0%N (setNth i y xs) =
 fold_right (fun v n => (valueWidth v+n)%N) 0%N xs.
Proof.
 revert xs. induction i; intros [|z xs] E W; cbn in *; try discriminate.
 - injection E as <-. now rewrite W.
 - now rewrite (IHi xs E W).
Qed.
Lemma replaceLeaf_valueWidth path y v v' : replaceLeaf path y v = Some v' ->
 valueWidth v' = valueWidth v.
Proof.
 revert v v'. induction path as [|i path IH]; intros [x|xs] v' E;
 cbn [replaceLeaf] in E; try discriminate.
 - destruct (Pos.eq_dec _ _) as [W|]; [|discriminate].
   injection E as <-; cbn; now rewrite W.
 - destruct (nth_error xs i) as [z|] eqn:Z; [|discriminate].
   destruct (replaceLeaf path y z) as [z'|] eqn:R; [|discriminate].
   injection E as <-; cbn [valueWidth]. eapply setNth_valueWidth; [exact Z|].
   now apply (IH z z').
Qed.
Lemma depositOne_binding e w after : Prepare.depositOne e w = Done after ->
 exists old v off,
 lookup e (slot (leaf (region w))) = Some old /\
 pathOffset (positions (leaf (region w))) old = Some off /\
 after = bind e (slot (leaf (region w))) v /\ valueWidth v = valueWidth old.
Proof.
 unfold Prepare.depositOne, readLeaf. destruct (lookup e (slot (leaf (region w)))) as [old|] eqn:O;
 cbn [fetch next]; [|discriminate].
 destruct (leafAt (positions (leaf (region w))) old) as [x|] eqn:X;
 cbn [fetch next]; [|discriminate].
 destruct (_ && _ && _); [|discriminate].
 unfold writeLeaf; rewrite O.
 destruct (replaceLeaf _ _ old) as [v|] eqn:R; cbn [option_map require next]; [|discriminate].
 intros [= <-]. destruct (leafAt_pathOffset _ _ _ X) as [off F].
 exists old, v, off. repeat split; auto. now apply (replaceLeaf_valueWidth _ _ _ _ R).
Qed.

Module EnvironmentMapFacts := WFacts_fun PositiveOrderedTypeBits PositiveMap.
Module EnvironmentMapProperties := WProperties_fun PositiveOrderedTypeBits PositiveMap.

Local Definition environment_slot_dec : forall a b : Slot, {a = b} + {a <> b}.
Proof. decide equality; apply symbol_id_eq_dec. Defined.

(* A fold-based filter is specified by lookup, not by tree equality. *)
Lemma projectMap_lookup vs ms k :
 PositiveMap.find k (projectMap vs ms) =
 match PositiveMap.find k vs with
 | None => None
 | Some v =>
   if N.eqb (N.land (match PositiveMap.find k ms with
     | Some m => m | None => fullMask v end) (fullMask v)) (fullMask v)
   then Some v else None
 end.
Proof.
 unfold projectMap.
 apply (EnvironmentMapProperties.fold_rec_bis
   (P := fun m acc => forall j, PositiveMap.find j acc =
     match PositiveMap.find j m with
     | None => None
     | Some v => if N.eqb (N.land (match PositiveMap.find j ms with
         | Some n => n | None => fullMask v end) (fullMask v)) (fullMask v)
         then Some v else None end)).
 - intros m m' acc E H j. rewrite <- (E j). apply H.
 - intro j. now rewrite !PositiveMap.gempty.
 - intros j v acc m Present Absent IH q.
   destruct (Pos.eq_dec j q) as [<-|D].
   + rewrite PositiveMap.gss.
     destruct (N.eqb _ _) eqn:C; [apply PositiveMap.gss|].
     rewrite IH. assert (F : PositiveMap.find j m = None).
     { destruct (PositiveMap.find j m) as [x|] eqn:F; auto.
       exfalso; apply Absent. exists x. now apply PositiveMap.find_2. }
     now rewrite F.
   + rewrite PositiveMap.gso by congruence.
     destruct (N.eqb _ _); [rewrite PositiveMap.gso by congruence|]; apply IH.
Qed.

Theorem fullProjection_fullKnown_equiv e : FullKnownEnv e ->
 EnvEquiv (fullProjection e) (partialData e).
Proof.
 intros H [s|s].
 - change (PositiveMap.find (symbolKey s) (projectMap (own (partialData e)) (partialMasks e)) = PositiveMap.find (symbolKey s) (own (partialData e))).
   rewrite projectMap_lookup. destruct (PositiveMap.find (symbolKey s) (own (partialData e))) as [v|] eqn:F; [|reflexivity].
   specialize (H (InstanceSlot s) v F).
   unfold maskAt, maskEntry in H; cbn [lookup] in H; rewrite F in H; now rewrite H.
 - change (PositiveMap.find (symbolKey s) (projectMap (locals (partialData e)) (localMasks e)) = PositiveMap.find (symbolKey s) (locals (partialData e))).
   rewrite projectMap_lookup. destruct (PositiveMap.find (symbolKey s) (locals (partialData e))) as [v|] eqn:F; [|reflexivity].
   specialize (H (LocalSlot s) v F).
   unfold maskAt, maskEntry in H; cbn [lookup] in H; rewrite F in H; now rewrite H.
Qed.

Corollary fullProjection_exact_equiv e : ExactFullEnv e ->
 EnvEquiv (fullProjection e) (partialData e).
Proof. intro H; apply fullProjection_fullKnown_equiv, exact_full_known; exact H. Qed.

Corollary fullProjection_fullEnv_equiv e : EnvEquiv (fullProjection (fullEnv e)) e.
Proof. apply fullProjection_fullKnown_equiv, fullEnv_fullKnown. Qed.

Lemma freshPartial_data e : partialData (freshPartial e) = freshFrame (partialData e).
Proof. reflexivity. Qed.
Lemma forgetPartial_data e i : partialData (forgetPartial e i) = forgetLocal (partialData e) i.
Proof. reflexivity. Qed.

Lemma maskAt_fresh_instance e s : maskAt (freshPartial e) (InstanceSlot s) = maskAt e (InstanceSlot s).
Proof. reflexivity. Qed.
Lemma maskAt_forget_other e i k : k <> LocalSlot i ->
 maskAt (forgetPartial e i) k = maskAt e k.
Proof.
 intro D. destruct k as [s|s]; [reflexivity|].
 assert (K : symbolKey i <> symbolKey s) by (intro E; apply symbolKey_inj in E; congruence).
 unfold maskAt, maskEntry, forgetPartial, forgetLocal, lookup; cbn.
 now rewrite !PositiveMap.gro by congruence.
Qed.

Lemma fullKnown_freshPartial e : FullKnownEnv e -> FullKnownEnv (freshPartial e).
Proof.
 intros H [s|s] v F.
 - apply (H (InstanceSlot s) v F).
 - change (PositiveMap.find (symbolKey s) (PositiveMap.empty Value) = Some v) in F; rewrite PositiveMap.gempty in F; discriminate.
Qed.

Lemma fullKnown_forgetPartial e i : FullKnownEnv e -> FullKnownEnv (forgetPartial e i).
Proof.
 intros H k v F. destruct (environment_slot_dec k (LocalSlot i)) as [->|D].
 - cbn [forgetPartial partialData forgetLocal lookup locals] in F.
   rewrite PositiveMap.grs in F; discriminate.
 - rewrite maskAt_forget_other by exact D. apply H.
   destruct k as [s|s]; [exact F|].
   cbn [forgetPartial partialData forgetLocal lookup locals] in F.
   rewrite PositiveMap.gro in F; [exact F|].
   intro E; apply symbolKey_inj in E; congruence.
Qed.

Lemma fullKnown_bindFull_preserved e k v : FullKnownEnv e -> FullKnownEnv (bindFull e k v).
Proof. intro H; apply fullCoverage_fullKnown, fullKnown_bindFull, fullCoverage_fullKnown; exact H. Qed.

Lemma exact_bindFull e k v : ExactFullEnv e -> ExactFullEnv (bindFull e k v).
Proof.
 intros H j x F. unfold bindFull in F |- *. rewrite bindPartial_data in F.
 destruct (environment_slot_dec k j) as [<-|D].
 - rewrite lookup_bind in F; injection F as <-. apply maskAt_bind_same.
 - rewrite lookup_other in F by exact D.
   rewrite maskAt_bind_other by exact D. now apply H.
Qed.

Lemma exact_freshPartial e : ExactFullEnv e -> ExactFullEnv (freshPartial e).
Proof. intros H [s|s] v F; [apply (H (InstanceSlot s) v F)|change (PositiveMap.find (symbolKey s) (PositiveMap.empty Value) = Some v) in F; rewrite PositiveMap.gempty in F; discriminate]. Qed.

Lemma exact_forgetPartial e i : ExactFullEnv e -> ExactFullEnv (forgetPartial e i).
Proof.
 intros H k v F. destruct (environment_slot_dec k (LocalSlot i)) as [->|D].
 - cbn [forgetPartial partialData forgetLocal lookup locals] in F.
   rewrite PositiveMap.grs in F; discriminate.
 - rewrite maskAt_forget_other by exact D. apply H.
   destruct k as [s|s]; [exact F|].
   cbn [forgetPartial partialData forgetLocal lookup locals] in F.
   rewrite PositiveMap.gro in F; [exact F|].
   intro E; apply symbolKey_inj in E; congruence.
Qed.
