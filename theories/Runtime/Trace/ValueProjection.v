Require Export Cyclith.Runtime.Trace.ExpressionView.
Require Import Cyclith.Activation.Exec.Value.
Require Import Cyclith.Activation.Exec.SzBits.
Require Import Cyclith.Activation.Exec.Operands.
Require Import Cyclith.Activation.Exec.Address.
Require Import Cyclith.Activation.Exec.Operators.
Require Import Cyclith.Activation.Exec.Eval.
Require Import Cyclith.Activation.Exec.Statement.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Spec.Storage.
Require Import Cyclith.Activation.Spec.Bits.
Require Import Cyclith.Activation.Proofs.BitLaws.
Require Import Cyclith.Activation.Proofs.Operands.
Require Import Cyclith.Activation.Proofs.Operators.
Require Import Cyclith.Activation.Spec.Operators.
From Stdlib Require Import Lia.
Import ListNotations.
Local Open Scope N_scope.

(* A projection is a contiguous window in declaration-order coordinates. *)
Lemma window_view changes a b v u x y off count :
  PartialView changes a v u ->
  valueShape x = valueShape y ->
  (forall l, ValueFits l x <-> ValueFits l y) ->
  List.length (valueLanes x) = N.to_nat count ->
  List.length (valueLanes y) = N.to_nat count ->
  (forall n, n < count ->
    nth_error (valueLanes x) (N.to_nat n) =
    nth_error (valueLanes v) (N.to_nat (off+n))) ->
  (forall n, n < count ->
    nth_error (valueLanes y) (N.to_nat n) =
    nth_error (valueLanes u) (N.to_nat (off+n))) ->
  (forall n, n < count -> ~ MayDiffer changes b n ->
    ~ MayDiffer changes a (off+n)) ->
  PartialView changes b x y.
Proof.
  intros V S F LX LY X Y A. constructor; auto. intros n H.
  destruct (N.lt_ge_cases n count) as [L|L].
  - rewrite X, Y by exact L. apply (view_lanes _ _ _ _ V). auto.
  - transitivity (@None bool); [apply nth_error_None|symmetry; apply nth_error_None]; lia.
Qed.

Lemma frozen_window changes a b v off count :
  baseSpan b = baseSpan a -> frozen b = true ->
  BoundedView a v -> off+count <= N.of_nat (List.length (valueLanes v)) ->
  forall n, n < count -> ~ MayDiffer changes b n ->
    ~ MayDiffer changes a (off+n).
Proof.
  intros S F B L n H A. unfold MayDiffer in *. rewrite S,F in A.
  destruct (baseSpan a) as [p|] eqn:P; [|tauto].
  destruct (frozen a) eqn:G; [exact A|].
  unfold BoundedView in B. rewrite P in B. specialize (B G).
  intro C. apply A. exists (low p+(off+n)). split; [lia|exact C].
Qed.

Lemma frozen_bounded a b x : baseSpan b = baseSpan a -> frozen b = true ->
  BoundedView b x.
Proof.
  intros S F. unfold BoundedView. rewrite S.
  destruct (baseSpan a); [rewrite F; discriminate|exact I].
Qed.

Definition FocusWindow a b off count :=
  (forall p, baseSpan a = Some p -> frozen a = false ->
    baseSpan b = Some (BitsOf (storage p) (low p+off) (low p+off+count)) /\
    frozen b = false) /\
  (baseSpan a = None -> baseSpan b = None) /\
  (frozen a = true -> baseSpan b = baseSpan a /\ frozen b = true).

Lemma focus_window_view changes a b v u x y off count :
  PartialView changes a v u -> BoundedView a v ->
  valueShape x = valueShape y ->
  (forall l, ValueFits l x <-> ValueFits l y) ->
  List.length (valueLanes x) = N.to_nat count ->
  List.length (valueLanes y) = N.to_nat count ->
  off+count <= N.of_nat (List.length (valueLanes v)) ->
  (forall n, n < count -> nth_error (valueLanes x) (N.to_nat n) =
    nth_error (valueLanes v) (N.to_nat (off+n))) ->
  (forall n, n < count -> nth_error (valueLanes y) (N.to_nat n) =
    nth_error (valueLanes u) (N.to_nat (off+n))) ->
  (FocusWindow a b off count \/ (baseSpan b = baseSpan a /\ frozen b = true)) ->
  PartialView changes b x y /\ BoundedView b x /\ BoundedView b y.
Proof.
  intros V B S F LX LY L X Y Cases.
  assert (Map : forall n, n < count -> ~ MayDiffer changes b n ->
    ~ MayDiffer changes a (off+n)).
  { destruct Cases as [[Win [None Frozen]]|[Same Fr]].
    - intros n H A. unfold MayDiffer in *.
      destruct (baseSpan a) as [p|] eqn:P.
      + destruct (frozen a) eqn:G.
        * destruct (Frozen eq_refl) as [Same Fr]. rewrite Same,Fr in A. exact A.
        * destruct (Win p eq_refl eq_refl) as [Same Fr]. rewrite Same,Fr in A.
          cbn in A. replace (low p+(off+n)) with (low p+off+n) by lia. exact A.
      + rewrite (None eq_refl) in A. tauto.
    - eapply frozen_window; eauto. }
  split; [eapply window_view; eauto|].
  assert (Bound : forall z, List.length (valueLanes z) = N.to_nat count -> BoundedView b z).
  { intros z Z. destruct Cases as [[Win [None Frozen]]|[Same Fr]].
    - unfold BoundedView. destruct (baseSpan a) as [p|] eqn:P.
      + destruct (frozen a) eqn:G.
        * destruct (Frozen eq_refl) as [Same Fr]. rewrite Fr.
          destruct (baseSpan b); [discriminate|exact I].
        * destruct (Win p eq_refl eq_refl) as [Same Fr]. rewrite Same. cbn. intros _. lia.
      + rewrite (None eq_refl). exact I.
    - eapply frozen_bounded; eauto. }
  split; now apply Bound.
Qed.

Lemma narrow_cases a t extra segment off count :
  (forall region, segment tt = Done region ->
    match region,t with
    | Address.Lanes i n,_ => Z.to_N i = off /\ N.pos n = count
    | Address.ElementAt i,Some (Unpacked _ l) => N.of_nat i*sizeOf l = off /\ sizeOf l = count
    | Address.ArrayPart i n,Some (Unpacked _ l) => N.of_nat i*sizeOf l = off /\ N.of_nat n*sizeOf l = count
    | _,_ => False end) ->
  FocusWindow a (narrow a t extra segment) off count \/
    (baseSpan (narrow a t extra segment) = baseSpan a /\
     frozen (narrow a t extra segment) = true).
Proof.
  intro H. destruct (baseSpan a) as [p|] eqn:P; destruct (frozen a) eqn:F;
    try (right; unfold narrow; rewrite P; try rewrite F; split; reflexivity).
  destruct (segment tt) as [[i n|i|i n]| | | |] eqn:E;
    try (right; unfold narrow; rewrite P,F,E; destruct t as [[q|r l]|]; split; reflexivity).
  - destruct (H _ eq_refl) as [<- <-]. left. unfold FocusWindow,narrow.
    rewrite P,F,E. destruct t as [[q|r l]|]; cbn; repeat split; intros; try discriminate;
      inversion H0; subst; reflexivity.
  - destruct t as [[q|r l]|]; try (specialize (H _ eq_refl); contradiction).
    destruct (H _ eq_refl) as [<- <-]. left. unfold FocusWindow,narrow.
    rewrite P,F,E. cbn. repeat split; intros; try discriminate; inversion H0; subst; reflexivity.
  - destruct t as [[q|r l]|]; try (specialize (H _ eq_refl); contradiction).
    destruct (H _ eq_refl) as [<- <-]. left. unfold FocusWindow,narrow.
    rewrite P,F,E. cbn. repeat split; intros; try discriminate; inversion H0; subst; reflexivity.
Qed.

Lemma select_cases d a t sel extra w region off count :
  (forall region,
    (take l <- require (shapeOf d t);
     take static <- runWindow d (ne_head (design_roots d))
       (statementBody (runStmt d (ne_head (design_roots d))
         (List.length (function_table d)+32)%nat)) emptyEnv sel;
     locate d t l static) = Done region ->
    (take l <- require (shapeOf d t); locate d t l w) = Done region) ->
  (take l <- require (shapeOf d t); locate d t l w) = Done region ->
  (match region,shapeOf d t with
    | Address.Lanes i n,_ => Z.to_N i = off /\ N.pos n = count
    | Address.ElementAt i,Some (Unpacked _ l) => N.of_nat i*sizeOf l = off /\ sizeOf l = count
    | Address.ArrayPart i n,Some (Unpacked _ l) => N.of_nat i*sizeOf l = off /\ N.of_nat n*sizeOf l = count
    | _,_ => False end) ->
  FocusWindow a (selectAccess d a t sel extra) off count \/
    (baseSpan (selectAccess d a t sel extra) = baseSpan a /\
     frozen (selectAccess d a t sel extra) = true).
Proof.
  intros Static Actual Region. unfold selectAccess. apply narrow_cases.
  intros r E. apply Static in E. rewrite Actual in E. inversion E; subst. exact Region.
Qed.

Lemma bits_fits x y : szWidth x = szWidth y ->
  forall l, ValueFits l (VBits x) <-> ValueFits l (VBits y).
Proof. intros W [p|r el]; cbn [ValueFits]; [now rewrite W|tauto]. Qed.

Lemma toLSB_error n (x : bits n) i : (Z.of_nat i < n)%Z ->
  nth_error (toLSB x) i = Some (lane x (Z.of_nat i)).
Proof.
  intro H. rewrite <- toLSB_nth by exact H.
  apply nth_error_nth'. rewrite toLSB_length. lia.
Qed.

Lemma slice_lanes x start width z :
  sliceBits start width (szValue x) = Some z ->
  forall n, n < N.pos width ->
  nth_error (valueLanes (VBits (Build_SzBits width z))) (N.to_nat n) =
  nth_error (valueLanes (VBits x)) (N.to_nat (Z.to_N start+n)).
Proof.
  intros E n H. apply slice_exact in E. destruct E as [A [B E]].
  assert (I : Z.of_nat (N.to_nat n) = Z.of_N n) by lia.
  assert (J : Z.of_nat (N.to_nat (Z.to_N start+n)) = (start+Z.of_N n)%Z).
  { rewrite N2Nat.inj_add, Nat2Z.inj_add, !N_nat_Z, Z2N.id by lia. reflexivity. }
  change (nth_error (toLSB z) (N.to_nat n) =
    nth_error (toLSB (szValue x)) (N.to_nat (Z.to_N start+n))).
  rewrite (toLSB_error _ z) by lia.
  rewrite (toLSB_error _ (szValue x)) by lia.
  f_equal. rewrite E by lia. f_equal. lia.
Qed.

Lemma narrow_window changes a t extra segment off count :
  (forall p, baseSpan a = Some p -> frozen a = false ->
    baseSpan (narrow a t extra segment) =
      Some (BitsOf (storage p) (low p+off) (low p+off+count)) /\
    frozen (narrow a t extra segment) = false) ->
  (forall n, n < count -> ~ MayDiffer changes (narrow a t extra segment) n ->
    ~ MayDiffer changes a (off+n)).
Proof.
  intros W n L H. unfold MayDiffer in *.
  destruct (baseSpan a) as [p|] eqn:P; [|tauto].
  destruct (frozen a) eqn:F.
  - unfold narrow in H. rewrite P,F in H. cbn in H. exact H.
  - destruct (W p eq_refl eq_refl) as [B G]. rewrite B,G in H. cbn in H.
    replace (low p + (off+n)) with (low p+off+n) by lia. exact H.
Qed.

Lemma narrow_bounded a t extra segment off count x :
  (List.length (valueLanes x) <= N.to_nat count)%nat ->
  (forall p, baseSpan a = Some p -> frozen a = false ->
    baseSpan (narrow a t extra segment) =
      Some (BitsOf (storage p) (low p+off) (low p+off+count)) /\
    frozen (narrow a t extra segment) = false) ->
  BoundedView (narrow a t extra segment) x.
Proof.
  intros L W. unfold BoundedView.
  destruct (baseSpan a) as [p|] eqn:P; destruct (frozen a) eqn:F.
  - unfold narrow. rewrite P,F. cbn. discriminate.
  - destruct (W p eq_refl eq_refl) as [B G]. rewrite B. cbn. intros _. lia.
  - unfold narrow. rewrite P. exact I.
  - unfold narrow. rewrite P. exact I.
Qed.

Lemma extract_view changes a t extra segment x y start width :
  (0 <= start)%Z ->
  segment tt = Done (Address.Lanes start width) ->
  PartialView changes a (VBits x) (VBits y) ->
  ResultView (fun v u =>
    PartialView changes (narrow a t extra segment) v u /\
    BoundedView (narrow a t extra segment) v /\
    BoundedView (narrow a t extra segment) u)
    (extract x start width) (extract y start width).
Proof.
  intros A Seg V.
  assert (W : szWidth x = szWidth y).
  { pose proof (view_shape _ _ _ _ V) as E. now injection E. }
  assert (Win : forall p, baseSpan a = Some p -> frozen a = false ->
    baseSpan (narrow a t extra segment) =
      Some (BitsOf (storage p) (low p+Z.to_N start)
        (low p+Z.to_N start+N.pos width)) /\
    frozen (narrow a t extra segment) = false).
  { intros p P F. unfold narrow. rewrite P,F,Seg. destruct t as [[q|r l]|]; split; reflexivity. }
  unfold extract.
  destruct (sliceBits start width (szValue x)) as [z|] eqn:X;
    destruct (sliceBits start width (szValue y)) as [q|] eqn:Y;
    cbn [safe next].
  - constructor. assert (LZ : List.length (valueLanes (VBits (Build_SzBits width z))) = N.to_nat (N.pos width)).
    { change (List.length (toLSB z) = N.to_nat (N.pos width)). rewrite toLSB_length. lia. }
    assert (LQ : List.length (valueLanes (VBits (Build_SzBits width q))) = N.to_nat (N.pos width)).
    { change (List.length (toLSB q) = N.to_nat (N.pos width)). rewrite toLSB_length. lia. }
    split.
    + eapply window_view with (off := Z.to_N start) (count := N.pos width);
        [exact V|reflexivity|apply bits_fits; reflexivity|exact LZ|exact LQ| | |].
      * exact (slice_lanes _ _ _ _ X).
      * exact (slice_lanes _ _ _ _ Y).
      * now apply narrow_window.
    + split; eapply narrow_bounded; eauto; lia.
  - apply slice_failure in Y. apply slice_exact in X. rewrite <- W in Y. exfalso. lia.
  - apply slice_failure in X. apply slice_exact in Y. rewrite W in X. exfalso. lia.
  - constructor.
Qed.

Theorem member_projection d changes : MemberProjection d changes.
Proof.
  intros a fi x y V B C. unfold memberValue.
  destruct (table_lookup field_id_eq_dec fi (field_table d)) as [f|] eqn:F;
    cbn [require next]; [|constructor].
  destruct (packedAtb d (field_type f)) as [p|] eqn:P;
    cbn [require next]; [|constructor].
  apply extract_view; [lia| |exact V]. unfold locateField.
  rewrite F. cbn [require next]. rewrite P. reflexivity.
Qed.

Lemma flat_length {A B} (f : A -> list B) xs k :
  Forall (fun x => List.length (f x) = k) xs ->
  List.length (flat_map f xs) = (List.length xs*k)%nat.
Proof.
  intro H. induction H; cbn; auto. rewrite length_app,H,IHForall. lia.
Qed.

Lemma flat_skip {A B} (f : A -> list B) xs k i :
  Forall (fun x => List.length (f x) = k) xs ->
  skipn (i*k) (flat_map f xs) = flat_map f (skipn i xs).
Proof.
  revert xs. induction i as [|i IH]; intros xs H; [reflexivity|].
  destruct xs as [|x xs]; [cbn; now rewrite skipn_nil|].
  inversion H as [|z zs Len Tail]; subst z zs. cbn [flat_map skipn].
  replace (S i*k)%nat with (List.length (f x)+i*k)%nat by lia.
  rewrite skipn_app, skipn_all2 by lia.
  replace (List.length (f x)+i*k-List.length (f x))%nat with (i*k)%nat by lia. cbn.
  apply IH; assumption.
Qed.

Lemma flat_first {A B} (f : A -> list B) xs k n :
  Forall (fun x => List.length (f x) = k) xs ->
  firstn (n*k) (flat_map f xs) = flat_map f (firstn n xs).
Proof.
  revert xs. induction n as [|n IH]; intros xs H; [reflexivity|].
  destruct xs as [|x xs]; [cbn; now rewrite firstn_nil|].
  inversion H as [|z zs Len Tail]; subst z zs. cbn [flat_map firstn].
  replace (S n*k)%nat with (List.length (f x)+n*k)%nat by lia.
  rewrite firstn_app, firstn_all2 by lia.
  replace (List.length (f x)+n*k-List.length (f x))%nat with (n*k)%nat by lia.
  rewrite IH by assumption. reflexivity.
Qed.

Lemma flat_nth {A B} (f : A -> list B) xs k i x :
  Forall (fun x => List.length (f x) = k) xs -> nth_error xs i = Some x ->
  forall n, (n < k)%nat ->
  nth_error (f x) n = nth_error (flat_map f xs) (i*k+n).
Proof.
  revert xs. induction i as [|i IH]; intros xs H E n L;
    destruct xs as [|y xs]; [discriminate| |discriminate|].
  - inversion E; subst y. inversion H as [|z zs Len Tail]; subst z zs. cbn.
    rewrite nth_error_app1 by lia. reflexivity.
  - inversion H as [|z zs Len Tail]; subst z zs. cbn [nth_error] in E. cbn [flat_map].
    rewrite nth_error_app2 by nia.
    replace (S i*k+n-List.length (f y))%nat with (i*k+n)%nat by nia.
    eapply IH; eauto.
Qed.

Section Arrays.
Context (fits_length : forall l v, ValueFits l v ->
  List.length (valueLanes v) = N.to_nat (sizeOf l)).
Context (fits_shape : forall l v u, ValueFits l v -> ValueFits l u ->
  valueShape v = valueShape u).
Context (fits_iff : forall l v u, ValueFits l v -> ValueFits l u ->
  forall q, ValueFits q v <-> ValueFits q u).

Lemma forall_take {A} (P : A -> Prop) xs n : Forall P xs -> Forall P (firstn n xs).
Proof. revert xs. induction n; intros [|x xs] H; cbn; constructor; inversion H; auto. Qed.
Lemma forall_drop {A} (P : A -> Prop) xs n : Forall P xs -> Forall P (skipn n xs).
Proof.
  revert xs. induction n; intros xs H; [exact H|].
  destruct xs as [|x xs]; [constructor|]. cbn. apply IHn. now inversion H.
Qed.

Lemma array_nth l xs i x : Forall (ValueFits l) xs ->
  nth_error xs i = Some x -> ValueFits l x.
Proof. intros H E. rewrite Forall_forall in H. apply H. now apply nth_error_In in E. Qed.

Lemma array_lengths l xs : Forall (ValueFits l) xs ->
  Forall (fun x => List.length (valueLanes x) = N.to_nat (sizeOf l)) xs.
Proof. apply Forall_impl. intros; now apply fits_length. Qed.

Lemma slice_fits l xs i n : Forall (ValueFits l) xs ->
  Forall (ValueFits l) (firstn n (skipn i xs)).
Proof.
  intro H. apply forall_take. apply forall_drop. exact H.
Qed.

Lemma array_slice_lanes l xs i n : Forall (ValueFits l) xs ->
  valueLanes (VArray (firstn n (skipn i xs))) =
  firstn (n*N.to_nat (sizeOf l))
    (skipn (i*N.to_nat (sizeOf l)) (valueLanes (VArray xs))).
Proof.
  intro F. cbn [valueLanes]. rewrite flat_skip by (now apply array_lengths).
  rewrite flat_first; [reflexivity|]. apply array_lengths.
  now apply forall_drop.
Qed.

Lemma array_element_view changes a b l xs ys i :
  Forall (ValueFits l) xs -> Forall (ValueFits l) ys ->
  List.length xs = List.length ys ->
  PartialView changes a (VArray xs) (VArray ys) -> BoundedView a (VArray xs) ->
  (FocusWindow a b (N.of_nat i*sizeOf l) (sizeOf l) \/
    (baseSpan b = baseSpan a /\ frozen b = true)) ->
  ResultView (fun x y => PartialView changes b x y /\ BoundedView b x /\ BoundedView b y)
    (require (nth_error xs i)) (require (nth_error ys i)).
Proof.
  intros FX FY Len V B Win.
  destruct (nth_error xs i) as [x|] eqn:X; destruct (nth_error ys i) as [y|] eqn:Y;
    cbn [require].
  - constructor. pose proof (array_nth _ _ _ _ FX X) as FitX.
    pose proof (array_nth _ _ _ _ FY Y) as FitY.
    eapply focus_window_view; [exact V|exact B|eapply fits_shape; eauto|
      eapply fits_iff; eauto|eapply fits_length; eauto|eapply fits_length; eauto| | | |exact Win].
    + cbn [valueLanes]. rewrite (flat_length _ _ _ (array_lengths _ _ FX)).
      assert (I : (i<List.length xs)%nat) by (apply nth_error_Some; congruence).
      rewrite Nat2N.inj_mul. nia.
    + intros n H. rewrite N2Nat.inj_add, N2Nat.inj_mul, Nat2N.id.
      apply flat_nth; [now apply array_lengths|exact X|lia].
    + intros n H. rewrite N2Nat.inj_add, N2Nat.inj_mul, Nat2N.id.
      apply flat_nth; [now apply array_lengths|exact Y|lia].
  - exfalso. apply nth_error_None in Y.
    assert ((i<List.length xs)%nat) by (apply nth_error_Some; congruence). lia.
  - exfalso. apply nth_error_None in X.
    assert ((i<List.length ys)%nat) by (apply nth_error_Some; congruence). lia.
  - constructor.
Qed.

Lemma array_part_view changes a b l xs ys i n :
  Forall (ValueFits l) xs -> Forall (ValueFits l) ys ->
  List.length xs = List.length ys -> (i+n <= List.length xs)%nat ->
  PartialView changes a (VArray xs) (VArray ys) -> BoundedView a (VArray xs) ->
  (FocusWindow a b (N.of_nat i*sizeOf l) (N.of_nat n*sizeOf l) \/
    (baseSpan b = baseSpan a /\ frozen b = true)) ->
  PartialView changes b (VArray (firstn n (skipn i xs))) (VArray (firstn n (skipn i ys))) /\
  BoundedView b (VArray (firstn n (skipn i xs))) /\
  BoundedView b (VArray (firstn n (skipn i ys))).
Proof.
  intros FX FY Len Range V B Win.
  assert (LX : List.length (firstn n (skipn i xs)) = n).
  { rewrite length_firstn, length_skipn. lia. }
  assert (LY : List.length (firstn n (skipn i ys)) = n).
  { rewrite length_firstn, length_skipn. lia. }
  assert (SX : valueShape (VArray (firstn n (skipn i xs))) = valueShape (VArray (firstn n (skipn i ys)))).
  { cbn [valueShape]. f_equal.
    pose proof (slice_fits _ _ i n FX) as A. pose proof (slice_fits _ _ i n FY) as C.
    assert (EqLen : List.length (firstn n (skipn i xs)) = List.length (firstn n (skipn i ys))) by lia.
    clear -A C EqLen fits_shape. revert C EqLen.
    generalize (firstn n (skipn i ys)) as zs.
    induction A; intros [|z zs] C EqLen; cbn in *; try discriminate; auto.
    inversion C; subst. f_equal; [eapply fits_shape; eauto|eapply IHA; eauto]. }
  assert (Equiv : forall q, ValueFits q (VArray (firstn n (skipn i xs))) <->
    ValueFits q (VArray (firstn n (skipn i ys)))).
  { intros q. destruct q as [p|rg el]; cbn [ValueFits]; [tauto|]. rewrite LX,LY.
    assert (All : forall zs ts, Forall (ValueFits l) zs -> Forall (ValueFits l) ts ->
      List.length zs = List.length ts ->
      (Forall (ValueFits el) zs <-> Forall (ValueFits el) ts)).
    { intros zs ts A. revert ts. induction A; intros [|z zs] C E; cbn in E;
        try discriminate; [split; constructor|].
      inversion C; subst. rewrite !Forall_cons_iff.
      rewrite (fits_iff _ _ _ H H2). rewrite (IHA zs H3) by lia. tauto. }
    pose proof (All _ _ (slice_fits _ _ i n FX) (slice_fits _ _ i n FY) ltac:(lia)) as E.
    tauto. }
  assert (Lengths : forall zs, Forall (ValueFits l) zs ->
    List.length zs = n -> List.length (valueLanes (VArray zs)) = N.to_nat (N.of_nat n*sizeOf l)).
  { intros zs A E. cbn [valueLanes]. rewrite (flat_length _ _ _ (array_lengths _ _ A)),E.
    now rewrite N2Nat.inj_mul,Nat2N.id. }
  eapply focus_window_view; [exact V|exact B|exact SX|exact Equiv| | | | | |exact Win].
  - apply Lengths; [now apply slice_fits|exact LX].
  - apply Lengths; [now apply slice_fits|exact LY].
  - cbn [valueLanes]. rewrite (flat_length _ _ _ (array_lengths _ _ FX)),Nat2N.inj_mul,N2Nat.id.
    rewrite <- N.mul_add_distr_r, <- Nat2N.inj_add. apply N.mul_le_mono_r. lia.
  - intros k K. rewrite (array_slice_lanes _ _ _ _ FX).
    rewrite nth_error_firstn.
    assert (LT : (N.to_nat k <? n*N.to_nat (sizeOf l))%nat = true).
    { apply Nat.ltb_lt. assert ((N.to_nat k < N.to_nat (N.of_nat n*sizeOf l))%nat) by lia.
      rewrite N2Nat.inj_mul,Nat2N.id in H. exact H. }
    rewrite LT.
    rewrite nth_error_skipn, N2Nat.inj_add,N2Nat.inj_mul,Nat2N.id. reflexivity.
  - intros k K. rewrite (array_slice_lanes _ _ _ _ FY).
    rewrite nth_error_firstn.
    assert (LT : (N.to_nat k <? n*N.to_nat (sizeOf l))%nat = true).
    { apply Nat.ltb_lt. assert ((N.to_nat k < N.to_nat (N.of_nat n*sizeOf l))%nat) by lia.
      rewrite N2Nat.inj_mul,Nat2N.id in H. exact H. }
    rewrite LT.
    rewrite nth_error_skipn, N2Nat.inj_add,N2Nat.inj_mul,Nat2N.id. reflexivity.
Qed.
End Arrays.

Lemma packed_select_view d changes a t sel extra w x y p :
  shapeOf d t = Some (Packed p) ->
  PartialView changes a (VBits x) (VBits y) -> BoundedView a (VBits x) ->
  (forall region,
    (take l <- require (shapeOf d t);
     take static <- runWindow d (ne_head (design_roots d))
       (statementBody (runStmt d (ne_head (design_roots d))
         (List.length (function_table d)+32)%nat)) emptyEnv sel;
     locate d t l static) = Done region ->
    (take l <- require (shapeOf d t); locate d t l w) = Done region) ->
  ResultView (fun v u => PartialView changes (selectAccess d a t sel extra) v u /\
    BoundedView (selectAccess d a t sel extra) v /\ BoundedView (selectAccess d a t sel extra) u)
    (selectValue d t (VBits x) w) (selectValue d t (VBits y) w).
Proof.
  intros Shape V B Static. unfold selectValue.
  destruct (dimension d (List.length (type_table d)) t) as [[r stride]|] eqn:D;
    cbn [require next]; [|constructor].
  destruct (bounds r w) as [[i j]| | | |] eqn:IJ; cbn [next]; try constructor.
  set (start := (Z.of_N (extent r-1-j)*Z.pos stride)%Z).
  set (width := (N.succ_pos (j-i)*stride)%positive).
  assert (Region : (take l <- require (shapeOf d t); locate d t l w) =
    Done (Address.Lanes start width)).
  { rewrite Shape. cbn [require next locate]. rewrite D. cbn [require next]. now rewrite IJ. }
  pose proof (select_cases d a t sel extra w _ (Z.to_N start) (N.pos width)
    Static Region ltac:(rewrite Shape; split; reflexivity)) as Win.
  assert (W : szWidth x = szWidth y).
  { pose proof (view_shape _ _ _ _ V) as E. now injection E. }
  unfold extract. destruct (sliceBits start width (szValue x)) as [z|] eqn:X;
    destruct (sliceBits start width (szValue y)) as [q|] eqn:Y; cbn [safe next].
  - constructor. eapply focus_window_view with (off := Z.to_N start) (count := N.pos width);
      [exact V|exact B|reflexivity|apply bits_fits; reflexivity| | | | | |exact Win].
    + change (List.length (toLSB z) = N.to_nat (N.pos width)). rewrite toLSB_length. lia.
    + change (List.length (toLSB q) = N.to_nat (N.pos width)). rewrite toLSB_length. lia.
    + change (Z.to_N start+N.pos width <= N.of_nat (List.length (toLSB (szValue x)))).
      rewrite toLSB_length. apply slice_exact in X. destruct X as [A [C E]]. lia.
    + exact (slice_lanes _ _ _ _ X).
    + exact (slice_lanes _ _ _ _ Y).
  - apply slice_exact in X. apply slice_failure in Y. rewrite <- W in Y. exfalso; lia.
  - apply slice_exact in Y. apply slice_failure in X. rewrite W in X. exfalso; lia.
  - constructor.
Qed.

Theorem select_projection
  (fits_length : forall l v, ValueFits l v -> List.length (valueLanes v) = N.to_nat (sizeOf l))
  (fits_shape : forall l v u, ValueFits l v -> ValueFits l u -> valueShape v = valueShape u)
  (fits_iff : forall l v u, ValueFits l v -> ValueFits l u -> forall q, ValueFits q v <-> ValueFits q u)
  d changes : SelectProjection d changes.
Proof.
  intros a t sel extra w v u Static [l [Shape [FV FU]]] V B C.
  destruct l as [p|r l]; destruct v as [x|xs], u as [y|ys];
    cbn [ValueFits] in FV,FU; try contradiction.
  - eapply packed_select_view; eauto.
  - destruct FV as [LX FX], FU as [LY FY].
    assert (Len : List.length xs = List.length ys) by lia.
    unfold selectValue. rewrite Shape.
    destruct (bounds r w) as [[i j]| | | |] eqn:IJ; cbn [next]; try constructor.
    assert (Range : i <= j < extent r).
    { apply Cyclith.Activation.Proofs.Operators.bounds_exact in IJ.
      unfold Cyclith.Activation.Spec.Operators.Bounds in IJ.
      destruct (endpoints r w); tauto. }
    assert (Region : (take q <- require (shapeOf d t); locate d t q w) =
      Done (match w with Single _ => Address.ElementAt (N.to_nat i)
        | _ => Address.ArrayPart (N.to_nat i) (S (N.to_nat (j-i))) end)).
    { rewrite Shape. cbn [require next locate]. now rewrite IJ. }
    destruct w.
    + eapply array_element_view; eauto.
      eapply select_cases; [exact Static|exact Region|]. rewrite Shape. split; reflexivity.
    + constructor. eapply array_part_view; eauto.
      * rewrite <- LX in Range. lia.
      * eapply select_cases; [exact Static|exact Region|]. rewrite Shape. split; reflexivity.
    + constructor. eapply array_part_view; eauto.
      * rewrite <- LX in Range. lia.
       * eapply select_cases; [exact Static|exact Region|]. rewrite Shape. split; reflexivity.
Qed.
