From Stdlib Require Import Lia FMapPositive RelationClasses.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Core.Layout Cyclith.Check.Core.Aggregate Cyclith.Check.Core.Expr.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Spec.Storage Cyclith.Activation.Spec.Claims.
Require Import Cyclith.Activation.Proofs.BitLaws.
Import ListNotations.

Lemma position_spec : PositionSpec.
Proof.
  unfold PositionSpec. intros r i n.
  unfold position, indexAt. destruct (Z.leb (range_left r) (range_right r));
    destruct (_ && _) eqn:B.
  all: first [rewrite andb_true_iff, Z.leb_le, N.ltb_lt in B |
              rewrite andb_false_iff, Z.leb_gt, N.ltb_ge in B].
  all: split; intro H; try discriminate; try (injection H as H); try f_equal; lia.
Qed.

Lemma position_valid r i : (exists n, position r i = Some n) <->
  (range_left r <= i <= range_right r \/ range_right r <= i <= range_left r)%Z.
Proof.
  assert (E : Z.of_N (extent r) = (1 + Z.abs (range_left r - range_right r))%Z).
  { unfold extent. rewrite N2Z.inj_succ, Zabs2N.id_abs. lia. }
  unfold position. destruct (Z.leb_spec (range_left r) (range_right r));
    destruct (_ && _) eqn:B.
  all: first [rewrite andb_true_iff, Z.leb_le, N.ltb_lt in B |
              rewrite andb_false_iff, Z.leb_gt, N.ltb_ge in B].
  all: split; [intros [n Eq]; try discriminate; lia | intro; try lia; eexists; reflexivity].
Qed.

Lemma packedOffset_spec : PackedOffsetSpec.
Proof.
  unfold PackedOffsetSpec. intros r stride i off.
  unfold packedOffset. split.
  - destruct (position r i) as [n|] eqn:E; [|discriminate].
    apply position_spec in E. intro H. injection H as <-. exists n. tauto.
  - intros [n [B [I ->]]]. rewrite (proj2 (position_spec _ _ _) (conj B I)). reflexivity.
Qed.

Lemma packedOffset_bounds r stride i off : packedOffset r stride i = Some off ->
  (0 <= off /\ off + Z.pos stride <= Z.of_N (extent r) * Z.pos stride)%Z.
Proof. rewrite (packedOffset_spec r stride i off). intros [n [B [_ ->]]]. nia. Qed.

Lemma valueAt_layout path l v (H : ValueFits l v) :
  match layoutAt path l, valueAt path v with
  | Some k, Some x => ValueFits k x
  | None, None => True
  | _, _ => False
  end.
Proof.
  revert l v H. induction path as [|i tail IH]; [exact (fun _ _ H => H)|].
  intros [p|r el] [x|xs] H; cbn [ValueFits] in H; try contradiction; [exact I|].
  destruct H as [L A]. cbn [layoutAt valueAt].
  destruct (nth_error xs i) as [y|] eqn:E.
  - assert (i < List.length xs)%nat by (apply nth_error_Some; congruence).
    destruct (N.ltb_spec (N.of_nat i) (extent r)); [|lia]. apply IH. rewrite Forall_forall in A.
    apply A. now apply nth_error_In in E.
  - apply nth_error_None in E. destruct (N.ltb_spec (N.of_nat i) (extent r)); [lia|exact I].
Qed.

Local Lemma setNth_same {A} i (x y : A) xs : nth_error xs i = Some x ->
  nth_error (setNth i y xs) i = Some y.
Proof.
  revert xs. induction i; intros [|a xs]; cbn; auto; discriminate.
Qed.

Local Lemma setNth_other {A} i j (y : A) xs : i <> j ->
  nth_error (setNth i y xs) j = nth_error xs j.
Proof.
  revert j xs. induction i; intros [|j] [|a xs] H; cbn; try reflexivity; [contradiction|].
  apply IHi. congruence.
Qed.

Local Lemma setNth_preserves {A} (P : A -> Prop) i y xs : Forall P xs -> P y ->
  List.length (setNth i y xs) = List.length xs /\ Forall P (setNth i y xs).
Proof.
  revert xs. induction i; intros [|a xs] H Y; cbn; inversion H; subst;
    try (split; [reflexivity|constructor; assumption]).
  destruct (IHi xs ltac:(assumption) Y) as [E F]. rewrite E. split; auto.
Qed.

Lemma replaceLeaf_domain path y v : (exists v', replaceLeaf path y v = Some v') <->
  exists x, leafAt path v = Some x /\ szWidth x = szWidth y.
Proof.
  unfold leafAt. revert v. induction path as [|i tail IH]; intros [x|xs];
    cbn [replaceLeaf valueAt]; try (split; [intros [? H]|intros [? [H _]]]; discriminate).
  - destruct (Pos.eq_dec _ _); split; [eauto|eauto|intros [? H]; discriminate|].
    intros [z [H W]]. congruence.
  - destruct (nth_error xs i) as [a|]; [|split; [intros [? H]|intros [? [H _]]]; discriminate].
    rewrite <- IH. destruct (replaceLeaf tail y a); cbn; split; intros [? H]; eauto; discriminate.
Qed.

Lemma replaceLeaf_same path y v v' : replaceLeaf path y v = Some v' ->
  valueAt path v' = Some (VBits y).
Proof.
  revert v v'. induction path as [|i tail IH]; intros [x|xs] v'; cbn [replaceLeaf]; try discriminate.
  - destruct (Pos.eq_dec _ _); [now intros [= <-]|discriminate].
  - destruct (nth_error xs i) as [a|] eqn:E; [|discriminate].
    destruct (replaceLeaf tail y a) as [z|] eqn:R; [|discriminate].
    intros [= <-]. cbn [valueAt]. rewrite (setNth_same i a z xs E). now apply (IH a).
Qed.

(* An ancestor array changes as a whole, so the frame rule for arbitrary
   distinct paths observes packed leaves only. *)
Lemma replaceLeaf_other path q y v v' : replaceLeaf path y v = Some v' ->
  path <> q -> leafAt q v' = leafAt q v.
Proof.
  unfold leafAt. revert q v v'. induction path as [|i tail IH]; intros q [x|xs] v';
    cbn [replaceLeaf]; try discriminate.
  - destruct (Pos.eq_dec _ _); [|discriminate]. intros [= <-] D.
    destruct q; [contradiction|reflexivity].
  - destruct (nth_error xs i) as [a|] eqn:E; [|discriminate].
    destruct (replaceLeaf tail y a) as [z|] eqn:R; [|discriminate].
    intros [= <-] D. destruct q as [|j q]; [reflexivity|]. cbn [valueAt].
    destruct (Nat.eq_dec i j) as [<-|N].
    + rewrite (setNth_same i a z xs E), E. eapply IH; [exact R|congruence].
    + now rewrite setNth_other.
Qed.

Lemma replaceLeaf_fits path y v v' l : ValueFits l v -> replaceLeaf path y v = Some v' ->
  ValueFits l v'.
Proof.
  revert v v' l. induction path as [|i tail IH]; intros [x|xs] v' [p|r el] H;
    cbn [ValueFits] in H; cbn [replaceLeaf]; try contradiction; try discriminate.
  - destruct (Pos.eq_dec _ _); [|discriminate]. intros [= <-]. cbn [ValueFits]. congruence.
  - destruct H as [L A]. destruct (nth_error xs i) as [a|] eqn:E; [|discriminate].
    destruct (replaceLeaf tail y a) as [z|] eqn:R; [|discriminate].
    intros [= <-]. cbn [ValueFits].
    assert (F : ValueFits el a) by (rewrite Forall_forall in A; apply A; eapply nth_error_In; eauto).
    destruct (setNth_preserves _ i _ _ A (IH a z el F R)) as [K T]. now rewrite K.
Qed.

Local Definition slot_dec : forall a b : Slot, {a = b} + {a <> b}.
Proof. decide equality; apply symbol_id_eq_dec. Defined.

Lemma instanceKey_inj i j : instanceKey i = instanceKey j -> i = j.
Proof.
  destruct i, j. intro H. apply (f_equal Pos.pred_N) in H.
  cbn [instanceKey] in H. now rewrite !N.pos_pred_succ in H; subst.
Qed.

Lemma symbolKey_inj s t : symbolKey s = symbolKey t -> s = t.
Proof.
  destruct s, t. intro H. apply (f_equal Pos.pred_N) in H.
  cbn [symbolKey] in H. now rewrite !N.pos_pred_succ in H; subst.
Qed.

Lemma child_empty i : child emptyTree i = None.
Proof. apply PositiveMap.gempty. Qed.

Lemma variables_install m i t : variables (install m i t) = variables m.
Proof. now destruct m. Qed.

Lemma child_install m i t : child (install m i t) i = Some t.
Proof. destruct m. apply PositiveMap.gss. Qed.

Lemma sibling m i j t : i <> j -> child (install m i t) j = child m j.
Proof.
  destruct m. intro H. apply PositiveMap.gso. intro K. apply instanceKey_inj in K. congruence.
Qed.

Lemma subtree m i t path : descend (i :: path) (install m i t) = descend path t.
Proof. cbn [descend]. now rewrite child_install. Qed.

Lemma outside m i j t path : i <> j ->
  descend (j :: path) (install m i t) = descend (j :: path) m.
Proof. intro H. cbn [descend]. now rewrite sibling by assumption. Qed.

Lemma child_save m e i : child (save m e) i = child m i.
Proof. now destruct m. Qed.

Lemma enter_save m e : enter (save m e) = freshFrame e.
Proof. now destruct m. Qed.

Lemma enter_install m i t : enter (install m i t) = enter m.
Proof. now destruct m. Qed.

Lemma lookup_empty a : lookup emptyEnv a = None.
Proof. destruct a; apply PositiveMap.gempty. Qed.

Lemma fresh_local e s : lookup (freshFrame e) (LocalSlot s) = None.
Proof. apply PositiveMap.gempty. Qed.

Lemma fresh_instance e s : lookup (freshFrame e) (InstanceSlot s) = lookup e (InstanceSlot s).
Proof. reflexivity. Qed.

Lemma lookup_bind e a v : lookup (bind e a v) a = Some v.
Proof. destruct a; apply PositiveMap.gss. Qed.

Lemma lookup_other e a b v : a <> b -> lookup (bind e a v) b = lookup e b.
Proof.
  intro D. destruct a, b; try reflexivity; apply PositiveMap.gso;
    intro E; apply symbolKey_inj in E; congruence.
Qed.

#[global] Instance env_equivalence : Equivalence EnvEquiv.
Proof.
  split.
  - intros e a. reflexivity.
  - intros e f H a. symmetry. apply H.
  - intros e f g H K a. now rewrite H, K.
Qed.

Lemma bind_equiv e f a v : EnvEquiv e f -> EnvEquiv (bind e a v) (bind f a v).
Proof.
  intros H b. destruct (slot_dec a b) as [<-|D];
    [now rewrite !lookup_bind|rewrite !lookup_other by assumption; apply H].
Qed.

Lemma bind_commute e a b x y : a <> b ->
  EnvEquiv (bind (bind e a x) b y) (bind (bind e b y) a x).
Proof.
  intros D c. destruct (slot_dec a c) as [F|A], (slot_dec b c) as [E|B];
    subst; try contradiction; repeat (rewrite lookup_bind || rewrite lookup_other by congruence);
    reflexivity.
Qed.

Lemma empty_fits d owner : EnvFits d owner emptyEnv.
Proof. intros a v. rewrite lookup_empty. discriminate. Qed.

Lemma fresh_fits d owner e : EnvFits d owner e -> EnvFits d owner (freshFrame e).
Proof.
  intros H [s|s] v; [rewrite fresh_instance; apply H|rewrite fresh_local; discriminate].
Qed.

Lemma bind_fits d owner e a v l : EnvFits d owner e -> SlotLayout d owner a l -> ValueFits l v ->
  EnvFits d owner (bind e a v).
Proof.
  intros H S V b x. destruct (slot_dec a b) as [<-|D].
  - rewrite lookup_bind. intros [= <-]. now exists l.
  - rewrite lookup_other by assumption. apply H.
Qed.

Lemma readWidth_exact : ReadWidthExact.
Proof.
  unfold ReadWidthExact. intros e a w x.
  unfold readWidth. destruct (readLeaf e a) as [v|]; [|split; discriminate].
  split.
  - destruct (atWidth w v) eqn:E; [|discriminate]. intros [= <-]. f_equal. now apply width_exact.
  - intros [= ->]. now rewrite read_back.
Qed.

Lemma writeLeaf_domain : WriteLeafDomain.
Proof.
  unfold WriteLeafDomain. intros e a y.
  unfold writeLeaf, readLeaf. destruct (lookup e _) as [v|];
    [|split; [intros [? H]|intros [? [H _]]]; discriminate].
  rewrite <- replaceLeaf_domain. destruct (replaceLeaf _ _ _); cbn;
    split; intros [? H]; eauto; discriminate.
Qed.

Lemma writeLeaf_same : WriteLeafSame.
Proof.
  unfold WriteLeafSame. intros e a y e'.
  unfold writeLeaf, readLeaf. destruct (lookup e _) as [v|]; [|discriminate].
  destruct (replaceLeaf _ _ _) as [z|] eqn:E; [|discriminate]. intros [= <-].
  rewrite lookup_bind. unfold leafAt. now rewrite (replaceLeaf_same _ _ _ _ E).
Qed.

Lemma writeLeaf_other : WriteLeafOther.
Proof.
  unfold WriteLeafOther. intros e a b y e'.
  destruct a as [a p], b as [b q]. cbv [writeLeaf readLeaf slot positions].
  destruct (lookup e a) as [v|] eqn:V; [|discriminate].
  destruct (replaceLeaf _ _ _) as [z|] eqn:E; [|discriminate]. intros [= <-] D.
  destruct (slot_dec a b) as [<-|N].
  - rewrite lookup_bind, V. eapply replaceLeaf_other; [exact E|congruence].
  - now rewrite lookup_other.
Qed.

Lemma writeLeaf_fits d owner e a y e' : EnvFits d owner e -> writeLeaf e a y = Some e' -> EnvFits d owner e'.
Proof.
  intros H. unfold writeLeaf. destruct (lookup e _) as [v|] eqn:V; [|discriminate].
  destruct (replaceLeaf _ _ _) as [z|] eqn:E; [|discriminate]. intros [= <-].
  destruct (H _ _ V) as [l [S F]]. eapply bind_fits; eauto using replaceLeaf_fits.
Qed.

Lemma readLeaf_equiv e f a : EnvEquiv e f -> readLeaf e a = readLeaf f a.
Proof. intro H. unfold readLeaf. now rewrite H. Qed.

Lemma writeLeaf_equiv e f a y e' : EnvEquiv e f -> writeLeaf e a y = Some e' ->
  exists f', writeLeaf f a y = Some f' /\ EnvEquiv e' f'.
Proof.
  intros H. unfold writeLeaf. rewrite (H (slot a)).
  destruct (lookup f _) as [v|]; [|discriminate].
  destruct (replaceLeaf _ _ _) as [z|]; [|discriminate].
  intros [= <-]. eexists. split; [reflexivity|now apply bind_equiv].
Qed.

Lemma readLeaf_layout d owner e a x : EnvFits d owner e -> readLeaf e a = Some x ->
  exists l p, SlotLayout d owner (slot a) l /\ layoutAt (positions a) l = Some (Packed p) /\
    szWidth x = packed_width p.
Proof.
  intros H. unfold readLeaf, leafAt. destruct (lookup e _) as [v|] eqn:V; [|discriminate].
  destruct (H _ _ V) as [l [S F]]. pose proof (valueAt_layout (positions a) l v F) as K.
  destruct (valueAt _ _) as [[y|xs]|]; try discriminate. intros [= <-].
  exists l. destruct (layoutAt _ _) as [[p|r el]|]; cbn [ValueFits] in K; try contradiction.
  now exists p.
Qed.

Lemma readLane_exact e a i b : readLane e a i = Some b <->
  exists x, readLeaf e a = Some x /\ (0 <= i < Z.pos (szWidth x))%Z /\ lane (szValue x) i = b.
Proof.
  unfold readLane. split.
  - destruct (readLeaf e a) as [x|]; [|discriminate].
    destruct (_ && _) eqn:B; [|discriminate]. rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in B.
    intros [= <-]. now exists x.
  - intros [x [X [[L R] <-]]]. rewrite X, (proj2 (Z.leb_le _ _) L), (proj2 (Z.ltb_lt _ _) R).
    reflexivity.
Qed.

(* Totality needs a binding as well as a valid path: EnvFits alone also
   holds for the empty environment. *)
Lemma readWidth_present : ReadWidthPresent.
Proof.
  unfold ReadWidthPresent. intros e a v l p.
  intros V F L. pose proof (valueAt_layout (positions a) l v F) as H. rewrite L in H.
  destruct (valueAt _ _) as [[[w x]|xs]|] eqn:E; cbn [ValueFits szWidth] in H; try contradiction.
  subst w. exists x. apply readWidth_exact. unfold readLeaf, leafAt. now rewrite V, E.
Qed.

#[global] Instance tree_equivalence : Equivalence TreeEquiv.
Proof.
  split.
  - intros m p. destruct (descend p m); [reflexivity|exact I].
  - intros m n E p. specialize (E p). destruct (descend p m), (descend p n);
      try contradiction; [symmetry; exact E|exact I].
  - intros m n k E F p. specialize (E p). specialize (F p).
    destruct (descend p m), (descend p n), (descend p k); try contradiction;
      [etransitivity; eassumption|exact I].
Qed.

Lemma install_equiv m n i t u : TreeEquiv m n -> TreeEquiv t u ->
  TreeEquiv (install m i t) (install n i u).
Proof.
  intros M T [|j p].
  - cbn [descend]. rewrite !enter_install. exact (M []).
  - destruct (instance_id_eq_dec i j) as [<-|D];
      [rewrite !subtree; apply T|rewrite !outside by assumption; apply M].
Qed.

Lemma restore_child m i t : child m i = Some t -> TreeEquiv (install m i t) m.
Proof.
  intros H [|j p].
  - cbn [descend]. rewrite enter_install. reflexivity.
  - destruct (instance_id_eq_dec i j) as [<-|D].
    + rewrite subtree. cbn [descend]. rewrite H. destruct (descend p t); [reflexivity|exact I].
    + rewrite outside by assumption. destruct (descend _ _); [reflexivity|exact I].
Qed.
