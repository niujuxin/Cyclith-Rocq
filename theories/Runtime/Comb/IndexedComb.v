From Stdlib Require Import List Bool FMapPositive NArith ZArith Lia Sorting.Permutation Sorting.Sorted.
Require Export Cyclith.Runtime.Core.IndexedExec.
Require Import Cyclith.Activation.Exec.Prepare.
Require Export Cyclith.Runtime.Comb.ConcreteComb.
Require Export Cyclith.Runtime.Comb.Capacity.
Require Import Cyclith.Check.Clock.
Require Import Cyclith.Check.Access.
Require Import Cyclith.Check.Core.Layout.
Require Import Cyclith.Runtime.Comb.CombSettling.
Require Import Cyclith.Runtime.Comb.CombCanonical.
Import ListNotations.

(* ===== Helpers for PositiveMap.tree ===== *)

Definition treeL {A} (t : PositiveMap.tree A) : PositiveMap.tree A :=
  match t with
  | PositiveMap.Leaf _ => PositiveMap.Leaf A
  | PositiveMap.Node l _ _ => l
  end.

Definition treeR {A} (t : PositiveMap.tree A) : PositiveMap.tree A :=
  match t with
  | PositiveMap.Leaf _ => PositiveMap.Leaf A
  | PositiveMap.Node _ _ r => r
  end.

Definition treeV {A} (t : PositiveMap.tree A) : option A :=
  match t with
  | PositiveMap.Leaf _ => None
  | PositiveMap.Node _ v _ => v
  end.

Lemma xfind_treeL_R {A} (t : PositiveMap.tree A) k :
  PositiveMap.find (xO k) t = PositiveMap.find k (treeL t) /\
  PositiveMap.find (xI k) t = PositiveMap.find k (treeR t).
Proof. destruct t; split; cbn; try reflexivity; rewrite !PositiveMap.gleaf; reflexivity. Qed.

Lemma find_xH_treeV {A} (t : PositiveMap.tree A) :
  PositiveMap.find xH t = treeV t.
Proof. destruct t; [apply PositiveMap.gleaf | reflexivity]. Qed.

(* word-level popcount *)

(* ===== Optimization #1: Word-level indexedKnownCountN ===== *)

Fixpoint popcountPos (p : positive) : N :=
  match p with
  | xH => 1%N
  | xI q => N.succ (popcountPos q)
  | xO q => popcountPos q
  end.

Definition popcountN (n : N) : N :=
  match n with
  | N0 => 0%N
  | Npos p => popcountPos p
  end.

Lemma popcountN_0 : popcountN 0%N = 0%N.
Proof. reflexivity. Qed.

Lemma popcountN_div2_step n :
  popcountN n = ((if N.testbit n 0%N then 1%N else 0%N) + popcountN (N.div2 n))%N.
Proof.
  destruct n as [|p]; [reflexivity|].
  destruct p as [q|q|]; cbn [popcountN popcountPos N.testbit N.div2 Pos.testbit]; lia.
Qed.

Lemma filter_testbit_seq_shift n k :
  N.of_nat (length (filter (fun bit => N.testbit n (N.of_nat bit)) (seq 0 (S k)))) =
  ((if N.testbit n 0%N then 1%N else 0%N) +
   N.of_nat (length (filter (fun bit => N.testbit (N.div2 n) (N.of_nat bit)) (seq 0 k))))%N.
Proof.
  cbn [seq filter].
  assert (Shift : filter (fun bit => N.testbit n (N.of_nat bit)) (seq 1 k) =
    map S (filter (fun bit => N.testbit (N.div2 n) (N.of_nat bit)) (seq 0 k))).
  { change (seq 1 k) with (seq (S 0) k).
    generalize 0 as s. revert k. induction k as [|k IH]; intro s; [reflexivity|].
    cbn [seq filter map].
    assert (Div : N.testbit (N.div2 n) (N.of_nat s) = N.testbit n (N.of_nat (S s))).
    { rewrite N.div2_spec, N.shiftr_spec by apply N.le_0_l. f_equal. lia. }
    rewrite Div. destruct (N.testbit n (N.of_nat (S s))); cbn [map]; now rewrite IH. }
  change (N.of_nat 0) with 0%N.
  destruct (N.testbit n 0%N) eqn:B; rewrite Shift; cbn [length]; rewrite length_map; lia.
Qed.

Lemma popcountN_land_ones_eq n width :
  popcountN (N.land n (N.ones width)) =
  N.of_nat (length (filter (fun bit => N.testbit n (N.of_nat bit)) (seq 0 (N.to_nat width)))).
Proof.
  remember (N.to_nat width) as k eqn:Hk.
  revert n width Hk. induction k as [|k IH]; intros n width Hk.
  - assert (W0 : width = 0%N) by lia. subst width.
    rewrite N.ones_0, N.land_0_r. reflexivity.
  - assert (Wk : width = N.succ (N.of_nat k)) by lia.
    rewrite filter_testbit_seq_shift.
    rewrite popcountN_div2_step.
    rewrite N.land_spec.
    assert (Bit0 : N.testbit (N.ones width) 0%N = true).
    { rewrite N.ones_spec_iff. lia. }
    rewrite Bit0, Bool.andb_true_r.
    assert (Div2Land : N.div2 (N.land n (N.ones width)) = N.land (N.div2 n) (N.ones (N.of_nat k))).
    { apply N.bits_inj. intro b.
      rewrite N.land_spec, !N.div2_spec, !N.shiftr_spec by apply N.le_0_l.
      rewrite N.land_spec.
      f_equal.
      apply eq_true_iff_eq. rewrite !N.ones_spec_iff. lia. }
    rewrite Div2Land.
    rewrite (IH (N.div2 n) (N.of_nat k) (eq_sym (Nat2N.id k))).
    reflexivity.
Qed.

Lemma filter_true_eq {A} (p : A -> bool) xs :
  (forall x, In x xs -> p x = true) -> filter p xs = xs.
Proof.
  intro H. induction xs as [|x rest IH]; [reflexivity|].
  cbn [filter]. rewrite (H x (or_introl eq_refl)).
  f_equal. apply IH. intros y I. apply H. now right.
Qed.

Lemma popcountN_ones w : popcountN (N.ones w) = w.
Proof.
  pose proof (popcountN_land_ones_eq (N.ones w) w) as H.
  rewrite N.land_diag in H. rewrite H.
  assert (All : filter (fun bit => N.testbit (N.ones w) (N.of_nat bit)) (seq 0 (N.to_nat w)) =
                seq 0 (N.to_nat w)).
  { apply filter_true_eq. intros b InB. apply in_seq in InB.
    rewrite N.ones_spec_iff. lia. }
  rewrite All, length_seq. lia.
Qed.

Definition countValueKnownN (v : Value) (m_opt : option Value) : N :=
  let w := linearWidth v in
  match m_opt with
  | None => w
  | Some m =>
      let full := N.ones w in
      let lm := N.land (linearValue m) full in
      if N.eqb lm full then w else popcountN lm
  end.

Lemma countValueKnownN_eq v m_opt :
  countValueKnownN v m_opt =
  N.of_nat (length (filter (fun bit =>
    let mask := match m_opt with None => N.ones (linearWidth v) | Some m => linearValue m end in
    N.ltb (N.of_nat bit) (linearWidth v) && N.testbit mask (N.of_nat bit))
    (seq 0 (N.to_nat (linearWidth v))))).
Proof.
  unfold countValueKnownN.
  destruct m_opt as [m|].
  - cbv zeta.
    assert (F : filter (fun bit => N.ltb (N.of_nat bit) (linearWidth v) &&
        N.testbit (linearValue m) (N.of_nat bit)) (seq 0 (N.to_nat (linearWidth v))) =
      filter (fun bit => N.testbit (linearValue m) (N.of_nat bit))
        (seq 0 (N.to_nat (linearWidth v)))).
    { apply filter_ext_in. intros b InB. apply in_seq in InB.
      assert (Lt : (N.of_nat b <? linearWidth v)%N = true) by (apply N.ltb_lt; lia).
      now rewrite Lt. }
    rewrite F, <- popcountN_land_ones_eq.
    destruct (N.eqb (N.land (linearValue m) (N.ones (linearWidth v)))
                    (N.ones (linearWidth v))) eqn:E.
    + apply N.eqb_eq in E. rewrite E. symmetry. apply popcountN_ones.
    + reflexivity.
  - assert (All : filter (fun bit => N.ltb (N.of_nat bit) (linearWidth v) &&
        N.testbit (N.ones (linearWidth v)) (N.of_nat bit)) (seq 0 (N.to_nat (linearWidth v))) =
      seq 0 (N.to_nat (linearWidth v))).
    { apply filter_true_eq. intros b InB. apply in_seq in InB.
      apply andb_true_iff. split; [apply N.ltb_lt | rewrite N.ones_spec_iff]; lia. }
    rewrite All, length_seq. lia.
Qed.

Fixpoint popcountMap (vs : PositiveMap.tree Value) (ms : PositiveMap.tree Value) : N :=
  match vs with
  | PositiveMap.Leaf _ => 0%N
  | PositiveMap.Node lv vv rv =>
      match ms with
      | PositiveMap.Leaf _ =>
          (popcountMap lv (PositiveMap.Leaf Value) +
           (match vv with Some v => linearWidth v | None => 0%N end) +
           popcountMap rv (PositiveMap.Leaf Value))%N
      | PositiveMap.Node lm vm rm =>
          (popcountMap lv lm +
           (match vv with Some v => countValueKnownN v vm | None => 0%N end) +
           popcountMap rv rm)%N
      end
  end.

Lemma append_xH_l k : FMapPositive.append xH k = k.
Proof. reflexivity. Qed.
Lemma append_xH_r i : FMapPositive.append i xH = i.
Proof. induction i; cbn; f_equal; auto. Qed.
Lemma append_assoc a b c : FMapPositive.append (FMapPositive.append a b) c = FMapPositive.append a (FMapPositive.append b c).
Proof. induction a; cbn; f_equal; auto. Qed.

Lemma fold_right_N_app {A} (f : A -> N) xs ys :
  fold_right (fun x n => (f x + n)%N) 0%N (xs ++ ys) =
  (fold_right (fun x n => (f x + n)%N) 0%N xs +
   fold_right (fun x n => (f x + n)%N) 0%N ys)%N.
Proof. induction xs; cbn; lia. Qed.

Lemma popcountMap_xelements vs ms root i :
  (forall k, PositiveMap.find k ms = PositiveMap.find (FMapPositive.append i k) root) ->
  popcountMap vs ms =
  fold_right (fun kv n =>
    (countValueKnownN (snd kv) (PositiveMap.find (fst kv) root) + n)%N)
    0%N (PositiveMap.xelements vs i).
Proof.
  revert ms i. induction vs as [|lv IHl vv rv IHr]; intros ms i Hfind;
    cbn [PositiveMap.xelements].
  - reflexivity.
  - assert (HL : forall k, PositiveMap.find k (treeL ms) =
        PositiveMap.find (FMapPositive.append (FMapPositive.append i (xO xH)) k) root).
    { intro k. rewrite <- (proj1 (xfind_treeL_R ms k)), Hfind, append_assoc. reflexivity. }
    assert (HR : forall k, PositiveMap.find k (treeR ms) =
        PositiveMap.find (FMapPositive.append (FMapPositive.append i (xI xH)) k) root).
    { intro k. rewrite <- (proj2 (xfind_treeL_R ms k)), Hfind, append_assoc. reflexivity. }
    assert (HV : treeV ms = PositiveMap.find i root).
    { rewrite <- find_xH_treeV, Hfind, append_xH_r. reflexivity. }
    assert (NodeEq : popcountMap (PositiveMap.Node lv vv rv) ms =
      (popcountMap lv (treeL ms) +
       (match vv with Some v => countValueKnownN v (treeV ms) | None => 0%N end) +
       popcountMap rv (treeR ms))%N).
    { destruct ms; reflexivity. }
    rewrite NodeEq.
    rewrite (IHl (treeL ms) (FMapPositive.append i (xO xH)) HL).
    rewrite (IHr (treeR ms) (FMapPositive.append i (xI xH)) HR).
    destruct vv as [v|]; rewrite fold_right_N_app; cbn [fold_right fst snd];
      [rewrite HV|]; lia.
Qed.

Lemma popcountMap_eq vs ms :
  popcountMap vs ms =
  fold_right (fun kv n =>
    (countValueKnownN (snd kv) (PositiveMap.find (fst kv) ms) + n)%N)
    0%N (PositiveMap.elements vs).
Proof.
  unfold PositiveMap.elements.
  apply popcountMap_xelements. intro k. reflexivity.
Qed.

Fixpoint knownCountNodeN (data : HMap) (masks : option HMap) : N :=
  let 'Node vs cs := data in
  let mvs := match masks with Some (Node mvs _) => mvs | None => PositiveMap.Leaf Value end in
  let mcs := match masks with Some (Node _ mcs) => mcs | None => PositiveMap.Leaf HMap end in
  (popcountMap vs mvs +
   (fix go (dc mc : PositiveMap.tree HMap) : N :=
      match dc with
      | PositiveMap.Leaf _ => 0%N
      | PositiveMap.Node dl dv dr =>
          match mc with
          | PositiveMap.Leaf _ =>
              (go dl (PositiveMap.Leaf HMap) +
               (match dv with Some d => knownCountNodeN d None | None => 0%N end) +
               go dr (PositiveMap.Leaf HMap))%N
          | PositiveMap.Node ml mv mr =>
              (go dl ml +
               (match dv with Some d => knownCountNodeN d mv | None => 0%N end) +
               go dr mr)%N
          end
      end) cs mcs)%N.

Definition indexedKnownCountN (snap : PartialHMap) : N :=
  knownCountNodeN (treeData snap) (Some (treeMasks snap)).

Lemma sum_N_of_nat {A} (f : A -> nat) xs :
  N.of_nat (fold_right Nat.add 0 xs) =
  fold_right (fun x n => (N.of_nat x + n)%N) 0%N xs.
Proof. induction xs; cbn; lia. Qed.

Lemma knownCountNodeN_sound fuel :
  forall snap path data masks,
  descend path (treeData snap) = Some data ->
  descend path (treeMasks snap) = masks ->
  treeDepth data <= fuel ->
  knownCountNodeN data masks = N.of_nat (knownCountAt fuel path snap).
Proof.
  induction fuel as [|fuel IH]; intros snap path [vs cs] masks HD HM Hdep.
  - cbn [treeDepth] in Hdep. lia.
  - cbn [knownCountNodeN knownCountAt]. rewrite HD.
    rewrite Nat2N.inj_add. f_equal.
    + rewrite popcountMap_eq.
      assert (VarsIn : forall xs, (forall k v, In (k, v) xs -> PositiveMap.find k vs = Some v) ->
        fold_right (fun kv n =>
          (countValueKnownN (snd kv)
            (PositiveMap.find (fst kv)
              match masks with Some (Node mvs _) => mvs | None => PositiveMap.Leaf Value end) + n)%N)
          0%N xs =
        N.of_nat (fold_right Nat.add 0
          (map (fun kv => length (filter (fun bit =>
            match laneObservation snap path (fst kv) (N.of_nat bit) with
            | Some _ => true | None => false end)
            (seq 0 (N.to_nat (linearWidth (snd kv)))))) xs))).
      { intro xs. induction xs as [|[k v] rest IHr]; intro Hin; cbn [map fold_right fst snd];
          [reflexivity|].
        rewrite Nat2N.inj_add, <- IHr by (intros k' v' I; apply Hin; now right).
        f_equal. rewrite countValueKnownN_eq. do 2 f_equal.
        apply filter_ext. intro bit.
        unfold laneObservation. rewrite HD, HM. cbn [variables].
        rewrite (Hin k v (or_introl eq_refl)).
        destruct masks as [[mvs mcs]|]; cbn [variables].
        - destruct (PositiveMap.find k mvs); destruct (N.ltb _ _ && N.testbit _ _); reflexivity.
        - rewrite PositiveMap.gleaf. destruct (N.ltb _ _ && N.testbit _ _); reflexivity. }
      apply VarsIn. intros k v I. now apply PositiveMap.elements_complete.
    + (* Children *)
      set (mvs_cs := match masks with Some (Node _ mcs) => mcs | None => PositiveMap.Leaf HMap end).
      assert (ChildBound : forall t i k sub,
        In (k, sub) (PositiveMap.xelements t i) ->
        treeDepth sub <=
          (fix depth (t : PositiveMap.tree HMap) : nat :=
            match t with
            | PositiveMap.Leaf _ => 0
            | PositiveMap.Node l v r => Nat.max (depth l)
                (Nat.max (match v with Some s => treeDepth s | None => 0 end) (depth r))
            end) t).
      { intro t. induction t as [|tl IHl tv tr IHr]; intros i k sub InT;
          cbn [PositiveMap.xelements] in InT; [contradiction|].
        cbn. destruct tv as [s|]; apply in_app_or in InT as [InL|InR].
        - specialize (IHl (FMapPositive.append i (xO xH)) k sub InL). lia.
        - destruct InR as [Eq|InR].
          + inversion Eq; subst. lia.
          + specialize (IHr (FMapPositive.append i (xI xH)) k sub InR). lia.
        - specialize (IHl (FMapPositive.append i (xO xH)) k sub InL). lia.
        - specialize (IHr (FMapPositive.append i (xI xH)) k sub InR). lia. }
      assert (GoEq : forall (dc mc : PositiveMap.tree HMap) (i : positive),
        (forall k, PositiveMap.find k mc =
          PositiveMap.find (FMapPositive.append i k) mvs_cs) ->
        (forall k sub, In (k, sub) (PositiveMap.xelements dc i) ->
          PositiveMap.find k cs = Some sub /\ treeDepth sub <= fuel) ->
        (fix go (dc mc : PositiveMap.tree HMap) : N :=
            match dc with
            | PositiveMap.Leaf _ => 0%N
            | PositiveMap.Node dl dv dr =>
                match mc with
                | PositiveMap.Leaf _ =>
                    (go dl (PositiveMap.Leaf HMap) +
                     (match dv with Some d => knownCountNodeN d None | None => 0%N end) +
                     go dr (PositiveMap.Leaf HMap))%N
                | PositiveMap.Node ml mv mr =>
                    (go dl ml +
                     (match dv with Some d => knownCountNodeN d mv | None => 0%N end) +
                     go dr mr)%N
                end
            end) dc mc =
        fold_right (fun kv n =>
          (N.of_nat (knownCountAt fuel (path ++ [instanceOfKey (fst kv)]) snap) + n)%N)
          0%N (PositiveMap.xelements dc i)).
      { intro dc. induction dc as [|dl IHl dv dr IHr]; intros mc i Hfind Hbound;
          cbn [PositiveMap.xelements].
        - reflexivity.
        - assert (HL : forall k, PositiveMap.find k (treeL mc) =
              PositiveMap.find (FMapPositive.append (FMapPositive.append i (xO xH)) k) mvs_cs).
          { intro k. rewrite <- (proj1 (xfind_treeL_R mc k)), Hfind, append_assoc. reflexivity. }
          assert (HR : forall k, PositiveMap.find k (treeR mc) =
              PositiveMap.find (FMapPositive.append (FMapPositive.append i (xI xH)) k) mvs_cs).
          { intro k. rewrite <- (proj2 (xfind_treeL_R mc k)), Hfind, append_assoc. reflexivity. }
          assert (HV : treeV mc = PositiveMap.find i mvs_cs).
          { rewrite <- find_xH_treeV, Hfind, append_xH_r. reflexivity. }
          assert (NodeEq : (fix go (dc mc : PositiveMap.tree HMap) : N :=
              match dc with
              | PositiveMap.Leaf _ => 0%N
              | PositiveMap.Node dl0 dv0 dr0 =>
                  match mc with
                  | PositiveMap.Leaf _ =>
                      (go dl0 (PositiveMap.Leaf HMap) +
                       (match dv0 with Some d => knownCountNodeN d None | None => 0%N end) +
                       go dr0 (PositiveMap.Leaf HMap))%N
                  | PositiveMap.Node ml mv mr =>
                      (go dl0 ml +
                       (match dv0 with Some d => knownCountNodeN d mv | None => 0%N end) +
                       go dr0 mr)%N
                  end
              end) (PositiveMap.Node dl dv dr) mc =
            ((fix go (dc mc : PositiveMap.tree HMap) : N :=
                match dc with
                | PositiveMap.Leaf _ => 0%N
                | PositiveMap.Node dl0 dv0 dr0 =>
                    match mc with
                    | PositiveMap.Leaf _ =>
                        (go dl0 (PositiveMap.Leaf HMap) +
                         (match dv0 with Some d => knownCountNodeN d None | None => 0%N end) +
                         go dr0 (PositiveMap.Leaf HMap))%N
                    | PositiveMap.Node ml mv mr =>
                        (go dl0 ml +
                         (match dv0 with Some d => knownCountNodeN d mv | None => 0%N end) +
                         go dr0 mr)%N
                    end
                end) dl (treeL mc) +
             (match dv with Some d => knownCountNodeN d (treeV mc) | None => 0%N end) +
             (fix go (dc mc : PositiveMap.tree HMap) : N :=
                match dc with
                | PositiveMap.Leaf _ => 0%N
                | PositiveMap.Node dl0 dv0 dr0 =>
                    match mc with
                    | PositiveMap.Leaf _ =>
                        (go dl0 (PositiveMap.Leaf HMap) +
                         (match dv0 with Some d => knownCountNodeN d None | None => 0%N end) +
                         go dr0 (PositiveMap.Leaf HMap))%N
                    | PositiveMap.Node ml mv mr =>
                        (go dl0 ml +
                         (match dv0 with Some d => knownCountNodeN d mv | None => 0%N end) +
                         go dr0 mr)%N
                    end
                end) dr (treeR mc))%N).
          { destruct mc; reflexivity. }
          rewrite NodeEq.
          destruct dv as [d|].
          + assert (HHere : PositiveMap.find i cs = Some d /\ treeDepth d <= fuel).
            { apply Hbound. apply in_or_app; right; now left. }
            destruct HHere as [FindD DepD].
            assert (DescD : descend (path ++ [instanceOfKey i]) (treeData snap) = Some d).
            { rewrite descend_append, HD. cbn [descend HMap.child].
              unfold HMap.child.
              replace (PositiveMap.find (instanceKey (instanceOfKey i)) cs) with (PositiveMap.find i cs)
                by (f_equal; symmetry; apply instanceKey_inverse).
              now rewrite FindD. }
            assert (DescM : descend (path ++ [instanceOfKey i]) (treeMasks snap) = treeV mc).
            { rewrite descend_append, HM, HV.
              destruct masks as [[mvs mcs]|]; cbn [descend HMap.child mvs_cs].
              - unfold HMap.child, mvs_cs.
                replace (PositiveMap.find (instanceKey (instanceOfKey i)) mcs) with (PositiveMap.find i mcs)
                  by (f_equal; symmetry; apply instanceKey_inverse).
                destruct (PositiveMap.find i mcs); reflexivity.
              - symmetry. apply PositiveMap.gleaf. }
            rewrite fold_right_N_app. cbn [fold_right fst snd].
            rewrite (IHl (treeL mc) (FMapPositive.append i (xO xH)) HL
              (fun k sub I => Hbound k sub (in_or_app _ _ _ (or_introl I)))).
            rewrite (IH snap (path ++ [instanceOfKey i]) d (treeV mc) DescD DescM DepD).
            rewrite (IHr (treeR mc) (FMapPositive.append i (xI xH)) HR
              (fun k sub I => Hbound k sub (in_or_app _ _ _ (or_intror (in_cons _ _ _ I))))).
            lia.
          + rewrite fold_right_N_app.
            rewrite (IHl (treeL mc) (FMapPositive.append i (xO xH)) HL
              (fun k sub I => Hbound k sub (in_or_app _ _ _ (or_introl I)))).
            rewrite (IHr (treeR mc) (FMapPositive.append i (xI xH)) HR
              (fun k sub I => Hbound k sub (in_or_app _ _ _ (or_intror I)))).
            lia. }
      assert (Hcs : forall k sub, In (k, sub) (PositiveMap.xelements cs 1%positive) ->
        PositiveMap.find k cs = Some sub /\ treeDepth sub <= fuel).
      { intros k sub I. split.
        - now apply PositiveMap.elements_complete.
        - exact (Nat.le_trans _ _ _ (ChildBound cs 1%positive k sub I) (le_S_n _ _ Hdep)). }
      specialize (GoEq cs mvs_cs 1%positive (fun k => eq_refl _) Hcs).
      rewrite GoEq.
      clear GoEq ChildBound Hcs.
      unfold PositiveMap.elements.
      induction (PositiveMap.xelements cs 1%positive) as [|[k sub] rest IHr];
        cbn [map fold_right fst snd]; [reflexivity|].
      rewrite Nat2N.inj_add, IHr. reflexivity.
Qed.

Theorem indexedKnownCountN_eq snap :
  indexedKnownCountN snap = informationRankN snap.
Proof.
  unfold indexedKnownCountN, informationRankN, knownCount.
  apply knownCountNodeN_sound; [reflexivity | reflexivity | lia].
Qed.

(* ===== Optimization #2: Lockstep indexedInformationCheckAt ===== *)

Definition valueAgrees (vb : Value) (mb_opt : option Value)
    (va_opt : option Value) (ma_opt : option Value) : bool :=
  let w := linearWidth vb in
  let full := N.ones w in
  let mb := match mb_opt with None => full | Some m => linearValue m end in
  let req := N.land mb full in
  if N.eqb req 0%N then true
  else match va_opt with
  | None => false
  | Some va =>
      let wa := linearWidth va in
      let ma := match ma_opt with None => N.ones wa | Some m => linearValue m end in
      let knownA := N.land ma (N.ones wa) in
      N.eqb (N.land req knownA) req &&
      N.eqb (N.land req (linearValue vb)) (N.land req (linearValue va))
  end.

Lemma valueAgrees_eq snapA snapB path k vb :
  match descend path (treeData snapA) with
  | Some n => PositiveMap.find k (variables n) = Some vb
  | None => False
  end ->
  valueAgrees vb
    (match descend path (treeMasks snapA) with Some ms => PositiveMap.find k (variables ms) | None => None end)
    (match descend path (treeData snapB) with Some n => PositiveMap.find k (variables n) | None => None end)
    (match descend path (treeMasks snapB) with Some ms => PositiveMap.find k (variables ms) | None => None end) =
  forallb (fun bit => laneAgrees snapA snapB path k (N.of_nat bit))
    (seq 0 (N.to_nat (linearWidth vb))).
Proof.
  intro Hfind.
  apply eq_true_iff_eq. rewrite forallb_forall.
  unfold valueAgrees. cbv zeta.
  destruct (descend path (treeData snapA)) as [nodeA|] eqn:DA; [|contradiction].
  set (w := linearWidth vb).
  set (mb := match match descend path (treeMasks snapA) with
                   | Some ms => PositiveMap.find k (variables ms) | None => None end with
             | None => N.ones w | Some m => linearValue m end).
  set (req := N.land mb (N.ones w)).
  assert (ObsA : forall b, (b < w)%N ->
    laneObservation snapA path k b =
    if N.testbit req b then Some (N.testbit (linearValue vb) b) else None).
  { intros b Hb. unfold laneObservation. rewrite DA, Hfind.
    assert (Lt : (b <? w)%N = true) by (apply N.ltb_lt; exact Hb).
    assert (ReqB : N.testbit req b = N.testbit mb b).
    { unfold req. rewrite N.land_spec.
      assert (O : N.testbit (N.ones w) b = true) by (apply N.ones_spec_iff; exact Hb).
      now rewrite O, Bool.andb_true_r. }
    unfold mb, w in *.
    destruct (descend path (treeMasks snapA)) as [msA|] eqn:MA;
      [destruct (PositiveMap.find k (variables msA)) as [mA|] eqn:FM|];
      cbn in *; rewrite Lt, Bool.andb_true_l, ReqB; reflexivity. }
  destruct (N.eqb req 0%N) eqn:Zero.
  - apply N.eqb_eq in Zero. split; [|reflexivity].
    intros _ bit InB. apply in_seq in InB.
    assert (Hb : (N.of_nat bit < w)%N) by lia.
    unfold laneAgrees. rewrite ObsA by exact Hb.
    rewrite Zero, N.bits_0. reflexivity.
  - destruct (match descend path (treeData snapB) with
              | Some n => PositiveMap.find k (variables n) | None => None end) as [va|] eqn:VB.
    + set (wa := linearWidth va).
      set (ma := match match descend path (treeMasks snapB) with
                       | Some ms => PositiveMap.find k (variables ms) | None => None end with
                 | None => N.ones wa | Some m => linearValue m end).
      set (knownA := N.land ma (N.ones wa)).
      assert (ObsB : forall b,
        laneObservation snapB path k b =
        if N.testbit knownA b then Some (N.testbit (linearValue va) b) else None).
      { intro b. unfold laneObservation.
        destruct (descend path (treeData snapB)) as [nodeB|] eqn:DB; [|discriminate].
        rewrite VB.
        assert (KB : N.testbit knownA b = (N.ltb b wa && N.testbit ma b)).
        { unfold knownA. rewrite N.land_spec, Bool.andb_comm. f_equal.
          apply eq_true_iff_eq. rewrite N.ones_spec_iff, N.ltb_lt. tauto. }
        unfold ma, wa in *.
        destruct (descend path (treeMasks snapB)) as [msB|] eqn:MB;
          [destruct (PositiveMap.find k (variables msB)) as [mB|] eqn:FMB|];
          cbn in *; rewrite KB; reflexivity. }
      rewrite andb_true_iff, !N.eqb_eq. split.
      * intros [Hcov Hval] bit InB. apply in_seq in InB.
        assert (Hb : (N.of_nat bit < w)%N) by lia.
        unfold laneAgrees. rewrite ObsA by exact Hb. rewrite ObsB.
        destruct (N.testbit req (N.of_nat bit)) eqn:RB; [|reflexivity].
        assert (KB : N.testbit knownA (N.of_nat bit) = true).
        { pose proof (f_equal (fun x => N.testbit x (N.of_nat bit)) Hcov) as E.
          cbn beta in E. rewrite N.land_spec, RB, Bool.andb_true_l in E. exact E. }
        rewrite KB.
        pose proof (f_equal (fun x => N.testbit x (N.of_nat bit)) Hval) as E.
        cbn beta in E. rewrite !N.land_spec, RB, !Bool.andb_true_l in E.
        rewrite E. apply Bool.eqb_reflx.
      * intro H. split; apply N.bits_inj; intro b; rewrite !N.land_spec.
        -- destruct (N.testbit req b) eqn:RB; [|apply Bool.andb_false_l].
           assert (Hb : (b < w)%N).
           { unfold req in RB. rewrite N.land_spec, Bool.andb_true_iff in RB.
             apply N.ones_spec_iff. exact (proj2 RB). }
           assert (InB : In (N.to_nat b) (seq 0 (N.to_nat w)))
             by (apply in_seq; lia).
           specialize (H (N.to_nat b) InB). rewrite N2Nat.id in H.
           unfold laneAgrees in H. rewrite ObsA in H by exact Hb.
           rewrite RB, ObsB in H.
           destruct (N.testbit knownA b); [reflexivity | discriminate].
        -- destruct (N.testbit req b) eqn:RB; [|rewrite !Bool.andb_false_l; reflexivity].
           assert (Hb : (b < w)%N).
           { unfold req in RB. rewrite N.land_spec, Bool.andb_true_iff in RB.
             apply N.ones_spec_iff. exact (proj2 RB). }
           assert (InB : In (N.to_nat b) (seq 0 (N.to_nat w)))
             by (apply in_seq; lia).
           specialize (H (N.to_nat b) InB). rewrite N2Nat.id in H.
           unfold laneAgrees in H. rewrite ObsA in H by exact Hb.
           rewrite RB, ObsB in H.
           destruct (N.testbit knownA b); [|discriminate].
           cbn in H. now apply Bool.eqb_prop in H.
    + split; [discriminate|]. intro H.
      assert (Ex : exists b, N.testbit req b = true).
      { destruct req as [|p] eqn:Req; [rewrite N.eqb_refl in Zero; discriminate|].
        clear -p. induction p as [q _|q IH|].
        - exists 0%N. reflexivity.
        - destruct IH as [b Hb]. exists (N.succ b).
          destruct b; cbn in *; [exact Hb | rewrite Pos.pred_N_succ; exact Hb].
        - exists 0%N. reflexivity. }
      destruct Ex as [b RB].
      assert (Hb : (b < w)%N).
      { unfold req in RB. rewrite N.land_spec, Bool.andb_true_iff in RB.
        apply N.ones_spec_iff. exact (proj2 RB). }
      specialize (H (N.to_nat b) (ltac:(apply in_seq; lia))).
      rewrite N2Nat.id in H. unfold laneAgrees in H.
      rewrite ObsA in H by exact Hb. rewrite RB in H.
      unfold laneObservation in H.
      destruct (descend path (treeData snapB)) as [nodeB|]; [|discriminate].
      rewrite VB in H. discriminate.
Qed.

Fixpoint valueMapAgrees (vb mb va ma : PositiveMap.tree Value) : bool :=
  match vb with
  | PositiveMap.Leaf _ => true
  | PositiveMap.Node lv vv rv =>
      valueMapAgrees lv (treeL mb) (treeL va) (treeL ma) &&
      (match vv with
       | None => true
       | Some v => valueAgrees v (treeV mb) (treeV va) (treeV ma)
       end) &&
      valueMapAgrees rv (treeR mb) (treeR va) (treeR ma)
  end.

Lemma valueMapAgrees_xelements vb mb va ma rmb rva rma i :
  (forall k, PositiveMap.find k mb = PositiveMap.find (FMapPositive.append i k) rmb) ->
  (forall k, PositiveMap.find k va = PositiveMap.find (FMapPositive.append i k) rva) ->
  (forall k, PositiveMap.find k ma = PositiveMap.find (FMapPositive.append i k) rma) ->
  valueMapAgrees vb mb va ma =
  forallb (fun kv => valueAgrees (snd kv)
    (PositiveMap.find (fst kv) rmb)
    (PositiveMap.find (fst kv) rva)
    (PositiveMap.find (fst kv) rma)) (PositiveMap.xelements vb i).
Proof.
  revert mb va ma i.
  induction vb as [|lv IHl vv rv IHr]; intros mb va ma i Hmb Hva Hma;
    cbn [valueMapAgrees PositiveMap.xelements]; [reflexivity|].
  assert (HL : forall (t rt : PositiveMap.t Value),
    (forall k, PositiveMap.find k t = PositiveMap.find (FMapPositive.append i k) rt) ->
    forall k, PositiveMap.find k (treeL t) = PositiveMap.find (FMapPositive.append (FMapPositive.append i (xO xH)) k) rt).
  { intros t rt Ht k. rewrite <- (proj1 (xfind_treeL_R t k)), Ht, append_assoc. reflexivity. }
  assert (HR : forall (t rt : PositiveMap.t Value),
    (forall k, PositiveMap.find k t = PositiveMap.find (FMapPositive.append i k) rt) ->
    forall k, PositiveMap.find k (treeR t) = PositiveMap.find (FMapPositive.append (FMapPositive.append i (xI xH)) k) rt).
  { intros t rt Ht k. rewrite <- (proj2 (xfind_treeL_R t k)), Ht, append_assoc. reflexivity. }
  assert (HV : forall (t rt : PositiveMap.t Value),
    (forall k, PositiveMap.find k t = PositiveMap.find (FMapPositive.append i k) rt) ->
    treeV t = PositiveMap.find i rt).
  { intros t rt Ht. rewrite <- find_xH_treeV, Ht, append_xH_r. reflexivity. }
  rewrite (IHl _ _ _ (FMapPositive.append i (xO xH)) (HL _ _ Hmb) (HL _ _ Hva) (HL _ _ Hma)).
  rewrite (IHr _ _ _ (FMapPositive.append i (xI xH)) (HR _ _ Hmb) (HR _ _ Hva) (HR _ _ Hma)).
  destruct vv as [v|]; rewrite forallb_app; cbn [forallb fst snd].
  - rewrite (HV _ _ Hmb), (HV _ _ Hva), (HV _ _ Hma).
    symmetry; apply Bool.andb_assoc.
  - now rewrite Bool.andb_true_r.
Qed.

Lemma valueMapAgrees_eq vb mb va ma :
  valueMapAgrees vb mb va ma =
  forallb (fun kv => valueAgrees (snd kv)
    (PositiveMap.find (fst kv) mb)
    (PositiveMap.find (fst kv) va)
    (PositiveMap.find (fst kv) ma)) (PositiveMap.elements vb).
Proof.
  unfold PositiveMap.elements.
  apply valueMapAgrees_xelements; intro k; reflexivity.
Qed.

Fixpoint infoCheckNode (fuel : nat) (db mb da ma : option HMap) : bool :=
  if optionalTreeSame db da && optionalTreeSame mb ma then true
  else match fuel with
  | 0 => false
  | S rest =>
      match db with
      | None => true
      | Some (Node vb cb) =>
          let mvb := match mb with Some (Node m _) => m | None => PositiveMap.Leaf Value end in
          let mcb := match mb with Some (Node _ c) => c | None => PositiveMap.Leaf HMap end in
          let dva := match da with Some (Node v _) => v | None => PositiveMap.Leaf Value end in
          let dca := match da with Some (Node _ c) => c | None => PositiveMap.Leaf HMap end in
          let mva := match ma with Some (Node m _) => m | None => PositiveMap.Leaf Value end in
          let mca := match ma with Some (Node _ c) => c | None => PositiveMap.Leaf HMap end in
          valueMapAgrees vb mvb dva mva &&
          (fix go (cb mc da_c ma_c : PositiveMap.tree HMap) : bool :=
             match cb with
             | PositiveMap.Leaf _ => true
             | PositiveMap.Node lc vc rc =>
                 go lc (treeL mc) (treeL da_c) (treeL ma_c) &&
                 (match vc with
                  | None => true
                  | Some sub => infoCheckNode rest (Some sub) (treeV mc) (treeV da_c) (treeV ma_c)
                  end) &&
                 go rc (treeR mc) (treeR da_c) (treeR ma_c)
             end) cb mcb dca mca
      end
  end.

Definition indexedInformationCheckAt (fuel : nat) (path : list InstanceId)
    (before after : PartialHMap) : bool :=
  infoCheckNode fuel
    (descend path (treeData before)) (descend path (treeMasks before))
    (descend path (treeData after))  (descend path (treeMasks after)).

Lemma infoCheckNode_eq fuel :
  forall before after path,
  infoCheckNode fuel
    (descend path (treeData before)) (descend path (treeMasks before))
    (descend path (treeData after))  (descend path (treeMasks after)) =
  informationCheckAt fuel path before after.
Proof.
  induction fuel as [|fuel IH]; intros before after path;
    cbn [infoCheckNode informationCheckAt]; unfold subtreeSame;
    destruct (optionalTreeSame (descend path (treeData before)) (descend path (treeData after)) &&
              optionalTreeSame (descend path (treeMasks before)) (descend path (treeMasks after)));
    try reflexivity.
  destruct (descend path (treeData before)) as [[vb cb]|] eqn:DB; [|reflexivity].
  f_equal.
  - rewrite valueMapAgrees_eq.
    assert (KeyEq : forall k v, In (k, v) (PositiveMap.elements vb) ->
      valueAgrees v
        (PositiveMap.find k match descend path (treeMasks before) with Some (Node m _) => m | None => PositiveMap.Leaf Value end)
        (PositiveMap.find k match descend path (treeData after) with Some (Node v _) => v | None => PositiveMap.Leaf Value end)
        (PositiveMap.find k match descend path (treeMasks after) with Some (Node m _) => m | None => PositiveMap.Leaf Value end) =
      forallb (fun bit => laneAgrees before after path k (N.of_nat bit))
        (seq 0 (N.to_nat (linearWidth v)))).
    { intros k v InV.
      assert (FV : PositiveMap.find k vb = Some v) by (now apply PositiveMap.elements_complete).
      rewrite <- (valueAgrees_eq before after path k v (ltac:(now rewrite DB))).
      f_equal;
        [destruct (descend path (treeMasks before)) as [[m1 m2]|]; [reflexivity | apply PositiveMap.gleaf] |
         destruct (descend path (treeData after)) as [[m1 m2]|]; [reflexivity | apply PositiveMap.gleaf] |
         destruct (descend path (treeMasks after)) as [[m1 m2]|]; [reflexivity | apply PositiveMap.gleaf]]. }
    apply eq_true_iff_eq. rewrite !forallb_forall. split; intros H [k v] InV;
      specialize (H (k, v) InV); cbn [fst snd] in *.
    + rewrite <- (KeyEq k v InV). exact H.
    + refine (eq_trans _ H). apply (KeyEq k v InV).
  - set (mcb := match descend path (treeMasks before) with Some (Node _ c) => c | None => PositiveMap.Leaf HMap end).
    set (dca := match descend path (treeData after) with Some (Node _ c) => c | None => PositiveMap.Leaf HMap end).
    set (mca := match descend path (treeMasks after) with Some (Node _ c) => c | None => PositiveMap.Leaf HMap end).
    assert (GoEq : forall (cb0 mc0 dc0 ma0 : PositiveMap.tree HMap) (i : positive),
      (forall k, PositiveMap.find k mc0 = PositiveMap.find (FMapPositive.append i k) mcb) ->
      (forall k, PositiveMap.find k dc0 = PositiveMap.find (FMapPositive.append i k) dca) ->
      (forall k, PositiveMap.find k ma0 = PositiveMap.find (FMapPositive.append i k) mca) ->
      (forall k sub, In (k, sub) (PositiveMap.xelements cb0 i) -> PositiveMap.find k cb = Some sub) ->
      (fix go (cb mc da_c ma_c : PositiveMap.tree HMap) : bool :=
         match cb with
         | PositiveMap.Leaf _ => true
         | PositiveMap.Node lc vc rc =>
             go lc (treeL mc) (treeL da_c) (treeL ma_c) &&
             (match vc with
              | None => true
              | Some sub => infoCheckNode fuel (Some sub) (treeV mc) (treeV da_c) (treeV ma_c)
              end) &&
             go rc (treeR mc) (treeR da_c) (treeR ma_c)
         end) cb0 mc0 dc0 ma0 =
      forallb (fun kv => informationCheckAt fuel (path ++ [instanceOfKey (fst kv)]) before after)
        (PositiveMap.xelements cb0 i)).
    { intro cb0. induction cb0 as [|lc IHl vc rc IHr]; intros mc0 dc0 ma0 i Hmc Hdc Hma Hin;
        cbn [PositiveMap.xelements]; [reflexivity|].
      assert (HL : forall (t rt : PositiveMap.t HMap),
        (forall k, PositiveMap.find k t = PositiveMap.find (FMapPositive.append i k) rt) ->
        forall k, PositiveMap.find k (treeL t) = PositiveMap.find (FMapPositive.append (FMapPositive.append i (xO xH)) k) rt).
      { intros t rt Ht k. rewrite <- (proj1 (xfind_treeL_R t k)), Ht, append_assoc. reflexivity. }
      assert (HR : forall (t rt : PositiveMap.t HMap),
        (forall k, PositiveMap.find k t = PositiveMap.find (FMapPositive.append i k) rt) ->
        forall k, PositiveMap.find k (treeR t) = PositiveMap.find (FMapPositive.append (FMapPositive.append i (xI xH)) k) rt).
      { intros t rt Ht k. rewrite <- (proj2 (xfind_treeL_R t k)), Ht, append_assoc. reflexivity. }
      assert (HV : forall (t rt : PositiveMap.t HMap),
        (forall k, PositiveMap.find k t = PositiveMap.find (FMapPositive.append i k) rt) ->
        treeV t = PositiveMap.find i rt).
      { intros t rt Ht. rewrite <- find_xH_treeV, Ht, append_xH_r. reflexivity. }
      destruct vc as [sub|].
      - rewrite (IHl _ _ _ (FMapPositive.append i (xO xH)) (HL _ _ Hmc) (HL _ _ Hdc) (HL _ _ Hma)
          (fun k s I => Hin k s (in_or_app _ _ _ (or_introl I)))).
        rewrite (IHr _ _ _ (FMapPositive.append i (xI xH)) (HR _ _ Hmc) (HR _ _ Hdc) (HR _ _ Hma)
          (fun k s I => Hin k s (in_or_app _ _ _ (or_intror (in_cons _ _ _ I))))).
        cbn [PositiveMap.xelements]. rewrite forallb_app. cbn [forallb fst snd].
        assert (FSub : PositiveMap.find i cb = Some sub)
          by (apply Hin; apply in_or_app; right; now left).
        rewrite (HV _ _ Hmc), (HV _ _ Hdc), (HV _ _ Hma).
        assert (D1 : descend (path ++ [instanceOfKey i]) (treeData before) = Some sub).
        { rewrite descend_append, DB. cbn [descend HMap.child].
          unfold HMap.child.
          replace (PositiveMap.find (instanceKey (instanceOfKey i)) cb) with (PositiveMap.find i cb)
            by (f_equal; symmetry; apply instanceKey_inverse).
          now rewrite FSub. }
        assert (D2 : descend (path ++ [instanceOfKey i]) (treeMasks before) =
          PositiveMap.find i mcb).
        { rewrite descend_append. unfold mcb.
          destruct (descend path (treeMasks before)) as [[m1 m2]|]; cbn [descend HMap.child].
          - unfold HMap.child.
            replace (PositiveMap.find (instanceKey (instanceOfKey i)) m2) with (PositiveMap.find i m2)
              by (f_equal; symmetry; apply instanceKey_inverse).
            destruct (PositiveMap.find i m2); reflexivity.
          - symmetry. apply PositiveMap.gleaf. }
        assert (D3 : descend (path ++ [instanceOfKey i]) (treeData after) =
          PositiveMap.find i dca).
        { rewrite descend_append. unfold dca.
          destruct (descend path (treeData after)) as [[m1 m2]|]; cbn [descend HMap.child].
          - unfold HMap.child.
            replace (PositiveMap.find (instanceKey (instanceOfKey i)) m2) with (PositiveMap.find i m2)
              by (f_equal; symmetry; apply instanceKey_inverse).
            destruct (PositiveMap.find i m2); reflexivity.
          - symmetry. apply PositiveMap.gleaf. }
        assert (D4 : descend (path ++ [instanceOfKey i]) (treeMasks after) =
          PositiveMap.find i mca).
        { rewrite descend_append. unfold mca.
          destruct (descend path (treeMasks after)) as [[m1 m2]|]; cbn [descend HMap.child].
          - unfold HMap.child.
            replace (PositiveMap.find (instanceKey (instanceOfKey i)) m2) with (PositiveMap.find i m2)
              by (f_equal; symmetry; apply instanceKey_inverse).
            destruct (PositiveMap.find i m2); reflexivity.
          - symmetry. apply PositiveMap.gleaf. }
        rewrite <- D1, <- D2, <- D3, <- D4, IH. symmetry; apply Bool.andb_assoc.
      - rewrite (IHl _ _ _ (FMapPositive.append i (xO xH)) (HL _ _ Hmc) (HL _ _ Hdc) (HL _ _ Hma)
          (fun k s I => Hin k s (in_or_app _ _ _ (or_introl I)))).
        rewrite (IHr _ _ _ (FMapPositive.append i (xI xH)) (HR _ _ Hmc) (HR _ _ Hdc) (HR _ _ Hma)
          (fun k s I => Hin k s (in_or_app _ _ _ (or_intror I)))).
        cbn [PositiveMap.xelements]. rewrite forallb_app.
        now rewrite Bool.andb_true_r. }
    unfold PositiveMap.elements.
    apply GoEq; try (intro k; reflexivity).
    intros k sub I. now apply PositiveMap.elements_complete.
Qed.

Theorem indexedInformationCheckAt_eq fuel path a b :
  indexedInformationCheckAt fuel path a b = informationCheckAt fuel path a b.
Proof. apply infoCheckNode_eq. Qed.

(* ===== Shared Path Trie (R1 EnvCache & R4 indexedDisjointEffects) ===== *)

Inductive PathNode (A : Type) :=
| MkPathNode (here : option A) (children : PositiveMap.tree (PathNode A)).
Arguments MkPathNode {A} _ _.

Definition emptyPathNode {A} : PathNode A := MkPathNode None (PositiveMap.Leaf (PathNode A)).

Fixpoint pathTrieFind {A} (p : list InstanceId) (t : PathNode A) : option A :=
  let 'MkPathNode h cs := t in
  match p with
  | [] => h
  | i :: rest =>
      match PositiveMap.find (instanceKey i) cs with
      | Some sub => pathTrieFind rest sub
      | None => None
      end
  end.

Fixpoint pathTrieUpdate {A} (p : list InstanceId) (f : option A -> A) (t : PathNode A)
    : PathNode A :=
  let 'MkPathNode h cs := t in
  match p with
  | [] => MkPathNode (Some (f h)) cs
  | i :: rest =>
      let k := instanceKey i in
      let sub := match PositiveMap.find k cs with Some s => s | None => emptyPathNode end in
      MkPathNode h (PositiveMap.add k (pathTrieUpdate rest f sub) cs)
  end.

Lemma pathTrieFind_empty {A} p : pathTrieFind p (@emptyPathNode A) = None.
Proof. destruct p; cbn; [reflexivity | rewrite PositiveMap.gleaf; reflexivity]. Qed.

Lemma pathTrieFind_update_eq {A} p (f : option A -> A) t :
  pathTrieFind p (pathTrieUpdate p f t) = Some (f (pathTrieFind p t)).
Proof.
  revert t. induction p as [|i rest IH]; intros [h cs]; cbn.
  - reflexivity.
  - rewrite PositiveMap.gss.
    destruct (PositiveMap.find (instanceKey i) cs) as [sub|].
    + apply IH.
    + rewrite IH, pathTrieFind_empty. reflexivity.
Qed.

Lemma pathTrieFind_update_ne {A} p q (f : option A -> A) t :
  p <> q -> pathTrieFind q (pathTrieUpdate p f t) = pathTrieFind q t.
Proof.
  revert q t. induction p as [|i rest IH]; intros [|j qrest] [h cs] Hne; cbn.
  - exfalso; auto.
  - reflexivity.
  - reflexivity.
  - destruct (instance_id_eq_dec i j) as [<-|D].
    + rewrite PositiveMap.gss.
      destruct (PositiveMap.find (instanceKey i) cs) as [sub|].
      * apply IH. congruence.
      * rewrite IH by congruence. apply pathTrieFind_empty.
    + rewrite PositiveMap.gso by (intro E; apply D; symmetry; destruct i, j; cbn in E; f_equal; apply (f_equal Pos.pred_N) in E; now rewrite !N.pos_pred_succ in E).
      reflexivity.
Qed.

Fixpoint pathTrieAll {A} (P : A -> bool) (t : PathNode A) : bool :=
  let 'MkPathNode h cs := t in
  match h with Some x => P x | None => true end &&
  (fix goTree (m : PositiveMap.tree (PathNode A)) : bool :=
     match m with
     | PositiveMap.Leaf _ => true
     | PositiveMap.Node l v r =>
         goTree l &&
         match v with Some sub => pathTrieAll P sub | None => true end &&
         goTree r
     end) cs.

Lemma pathTrieAll_spec {A} (P : A -> bool) t :
  pathTrieAll P t = true <-> forall p x, pathTrieFind p t = Some x -> P x = true.
Proof.
  revert t. fix IH 1. intros [h cs]; cbn [pathTrieAll].
  rewrite Bool.andb_true_iff.
  assert (Ht : forall m,
    (fix goTree (m0 : PositiveMap.tree (PathNode A)) : bool :=
       match m0 with
       | PositiveMap.Leaf _ => true
       | PositiveMap.Node l v r =>
           goTree l &&
           match v with Some sub => pathTrieAll P sub | None => true end &&
           goTree r
       end) m = true <->
    forall k sub, PositiveMap.find k m = Some sub ->
      forall p x, pathTrieFind p sub = Some x -> P x = true).
  { intro m. induction m as [|l IHl v r IHr]; cbn.
    - split; [intros _ k sub F; rewrite PositiveMap.gleaf in F; discriminate | auto].
    - rewrite !Bool.andb_true_iff, IHl, IHr.
      destruct v as [sub|].
      + rewrite (IH sub). split.
        * intros [[L V] R] k s F q x Q.
          destruct k; cbn in F; [exact (R k s F q x Q) | exact (L k s F q x Q) | injection F as <-; exact (V q x Q)].
        * intro Hall. repeat split.
          -- intros k s F. exact (Hall (xO k) s F).
          -- intros q x Q. exact (Hall xH sub eq_refl q x Q).
          -- intros k s F. exact (Hall (xI k) s F).
      + split.
        * intros [[L _] R] k s F q x Q.
          destruct k; cbn in F; [exact (R k s F q x Q) | exact (L k s F q x Q) | discriminate].
        * intro Hall. repeat split.
          -- intros k s F. exact (Hall (xO k) s F).
          -- intros k s F. exact (Hall (xI k) s F). }
  rewrite Ht. split.
  - intros [Hh Hcs] [|j rest] x F; cbn in F.
    + rewrite F in Hh. exact Hh.
    + destruct (PositiveMap.find (instanceKey j) cs) as [sub|] eqn:Fs; [|discriminate].
      exact (Hcs (instanceKey j) sub Fs rest x F).
  - intro Hall. split.
    + destruct h as [x|]; [exact (Hall [] x eq_refl) | reflexivity].
    + intros k sub Fs q x Q.
      assert (Fk : PositiveMap.find (instanceKey (instanceOfKey k)) cs = Some sub)
        by (rewrite instanceOfKey_inverse; exact Fs).
      exact (Hall (instanceOfKey k :: q) x ltac:(cbn [pathTrieFind]; rewrite Fk; exact Q)).
Qed.

(* ===== R1: Per-round EnvCache ===== *)

Definition EnvCache := PathNode (Result PartialEnv).

Definition EnvCacheValid (snap : PartialHMap) (c : EnvCache) : Prop :=
  forall p r, pathTrieFind p c = Some r -> r = partialNode p snap.

Definition envCacheAdd (snap : PartialHMap) (c : EnvCache) (p : list InstanceId) : EnvCache :=
  match pathTrieFind p c with
  | Some _ => c
  | None => pathTrieUpdate p (fun _ => partialNode p snap) c
  end.

Definition buildEnvCache (snap : PartialHMap) (paths : list (list InstanceId)) : EnvCache :=
  fold_left (envCacheAdd snap) paths emptyPathNode.

Definition envCacheLookup (c : EnvCache) (snap : PartialHMap) (p : list InstanceId)
    : Result PartialEnv :=
  match pathTrieFind p c with
  | Some r => r
  | None => partialNode p snap
  end.

Lemma buildEnvCache_valid snap paths : EnvCacheValid snap (buildEnvCache snap paths).
Proof.
  unfold buildEnvCache.
  assert (H : forall c, EnvCacheValid snap c ->
    EnvCacheValid snap (fold_left (envCacheAdd snap) paths c)).
  { induction paths as [|p rest IH]; intros c Hc; [exact Hc|].
    cbn [fold_left]. apply IH. unfold envCacheAdd.
    destruct (pathTrieFind p c); [exact Hc|].
    intros q r F.
    destruct (list_eq_dec instance_id_eq_dec p q) as [<-|D].
    - rewrite pathTrieFind_update_eq in F. congruence.
    - rewrite pathTrieFind_update_ne in F by exact D. exact (Hc q r F). }
  apply H. intros p r F. rewrite pathTrieFind_empty in F. discriminate.
Qed.

Lemma envCacheLookup_eq c snap p :
  EnvCacheValid snap c -> envCacheLookup c snap p = partialNode p snap.
Proof.
  intro Hv. unfold envCacheLookup.
  destruct (pathTrieFind p c) as [r|] eqn:F; [exact (Hv p r F) | reflexivity].
Qed.

(* ===== R4: O(D*W) indexedDisjointEffects ===== *)

Local Lemma symbolKey_inj a b : symbolKey a = symbolKey b -> a = b.
Proof.
  destruct a, b; cbn; intro E; f_equal.
  apply (f_equal Pos.pred_N) in E; now rewrite !N.pos_pred_succ in E.
Qed.

Lemma laneBaseOffset_upper l path start w base :
  laneBaseOffset l path start w = Some base ->
  (base + N.pos w <= sizeOf l)%N.
Proof.
  revert l base. induction path as [|j rest IH]; intros [p|r el] base H;
    cbn [laneBaseOffset] in H; try discriminate.
  - destruct (_ && _) eqn:Ok; [|discriminate].
    apply andb_true_iff in Ok as [Lo Hi]. apply Z.leb_le in Lo. apply Z.leb_le in Hi.
    injection H as <-. change (sizeOf (Packed p)) with (N.pos (packed_width p)). lia.
  - destruct (N.of_nat j <? extent r)%N eqn:Ok; [|discriminate].
    apply N.ltb_lt in Ok.
    destruct (laneBaseOffset el rest start w) as [n|] eqn:Hn; [|discriminate].
    cbn [option_map] in H. injection H as <-.
    specialize (IH el n Hn).
    change (sizeOf (Unpacked r el)) with (extent r * sizeOf el)%N.
    assert (Step : ((N.of_nat j + 1) * sizeOf el <= extent r * sizeOf el)%N)
      by (apply N.mul_le_mono_r; lia).
    rewrite N.mul_add_distr_r, N.mul_1_l in Step. lia.
Qed.

Lemma laneBaseOffset_same_path l path st1 w1 b1 st2 w2 b2 :
  laneBaseOffset l path st1 w1 = Some b1 ->
  laneBaseOffset l path st2 w2 = Some b2 ->
  (Z.of_N b1 - st1 = Z.of_N b2 - st2)%Z.
Proof.
  revert l b1 b2. induction path as [|j rest IH]; intros [p|r el] b1 b2 H1 H2;
    cbn [laneBaseOffset] in *; try discriminate.
  - destruct ((0 <=? st1)%Z && _) eqn:Ok1; [|discriminate].
    destruct ((0 <=? st2)%Z && _) eqn:Ok2; [|discriminate].
    apply andb_true_iff in Ok1 as [Lo1 _]. apply Z.leb_le in Lo1.
    apply andb_true_iff in Ok2 as [Lo2 _]. apply Z.leb_le in Lo2.
    injection H1 as <-. injection H2 as <-. lia.
  - destruct (N.of_nat j <? extent r)%N; [|discriminate].
    destruct (laneBaseOffset el rest st1 w1) as [n1|] eqn:E1; [|discriminate].
    destruct (laneBaseOffset el rest st2 w2) as [n2|] eqn:E2; [|discriminate].
    cbn [option_map] in H1, H2. injection H1 as <-. injection H2 as <-.
    specialize (IH el n1 n2 E1 E2). lia.
Qed.

Lemma laneBaseOffset_diff_path_disjoint l p1 p2 st1 w1 b1 st2 w2 b2 :
  p1 <> p2 ->
  laneBaseOffset l p1 st1 w1 = Some b1 ->
  laneBaseOffset l p2 st2 w2 = Some b2 ->
  (b1 + N.pos w1 <= b2)%N \/ (b2 + N.pos w2 <= b1)%N.
Proof.
  revert p2 l b1 b2. induction p1 as [|j1 r1 IH]; intros [|j2 r2] [p|r el] b1 b2 Hne H1 H2;
    cbn [laneBaseOffset] in *; try discriminate; try contradiction.
  destruct (N.of_nat j1 <? extent r)%N eqn:O1; [|discriminate].
  destruct (N.of_nat j2 <? extent r)%N eqn:O2; [|discriminate].
  destruct (laneBaseOffset el r1 st1 w1) as [n1|] eqn:E1; [|discriminate].
  destruct (laneBaseOffset el r2 st2 w2) as [n2|] eqn:E2; [|discriminate].
  cbn [option_map] in H1, H2. injection H1 as <-. injection H2 as <-.
  pose proof (laneBaseOffset_upper el r1 st1 w1 n1 E1) as U1.
  pose proof (laneBaseOffset_upper el r2 st2 w2 n2 E2) as U2.
  destruct (Nat.eq_dec j1 j2) as [<-|Dj].
  - assert (Hr : r1 <> r2) by congruence.
    destruct (IH r2 el n1 n2 Hr E1 E2); [left; lia | right; lia].
  - destruct (lt_dec j1 j2) as [Lt|Ge].
    + left.
      assert (M : ((N.of_nat j1 + 1) * sizeOf el <= N.of_nat j2 * sizeOf el)%N)
        by (apply N.mul_le_mono_r; lia).
      rewrite N.mul_add_distr_r, N.mul_1_l in M. lia.
    + right.
      assert (M : ((N.of_nat j2 + 1) * sizeOf el <= N.of_nat j1 * sizeOf el)%N)
        by (apply N.mul_le_mono_r; lia).
      rewrite N.mul_add_distr_r, N.mul_1_l in M. lia.
Qed.

Lemma testbit_rangeMask b w i :
  N.testbit (N.shiftl (lowOnes w) b) i = true <-> (b <= i < b + w)%N.
Proof.
  destruct (N.lt_ge_cases i b) as [Lt|Ge].
  - rewrite N.shiftl_spec_low by exact Lt. split; [discriminate | lia].
  - rewrite N.shiftl_spec_high' by exact Ge. unfold lowOnes.
    rewrite N.ones_spec_iff. lia.
Qed.

Lemma rangeMasks_disjoint_iff b1 w1 b2 w2 :
  N.eqb (N.land (N.shiftl (lowOnes w1) b1) (N.shiftl (lowOnes w2) b2)) 0%N = true <->
  (w1 = 0%N \/ w2 = 0%N \/ (b1 + w1 <= b2)%N \/ (b2 + w2 <= b1)%N).
Proof.
  rewrite N.eqb_eq. split.
  - intro H.
    destruct (N.eq_dec w1 0%N); [now left|].
    destruct (N.eq_dec w2 0%N); [right; now left|].
    right; right.
    destruct (N.le_gt_cases (b1 + w1) b2); [now left|].
    destruct (N.le_gt_cases (b2 + w2) b1); [now right|].
    exfalso. set (i := N.max b1 b2).
    assert (B1 : N.testbit (N.shiftl (lowOnes w1) b1) i = true)
      by (apply testbit_rangeMask; lia).
    assert (B2 : N.testbit (N.shiftl (lowOnes w2) b2) i = true)
      by (apply testbit_rangeMask; lia).
    pose proof (f_equal (fun x => N.testbit x i) H) as E.
    cbn beta in E. rewrite N.land_spec, B1, B2, N.bits_0 in E. discriminate.
  - intro H. apply N.bits_inj. intro i. rewrite N.land_spec, N.bits_0.
    destruct (N.testbit (N.shiftl (lowOnes w1) b1) i) eqn:B1; [|reflexivity].
    destruct (N.testbit (N.shiftl (lowOnes w2) b2) i) eqn:B2; [|reflexivity].
    apply testbit_rangeMask in B1. apply testbit_rangeMask in B2. lia.
Qed.

Definition classifySeg (ix : DesignIndex) (s : Segment) : option (positive * N) :=
  match slot (leaf s) with
  | InstanceSlot sym =>
      match ixSymbol ix sym with
      | Some decl =>
          match ixShape ix (symbol_type decl) with
          | Some symL =>
              match laneBaseOffset symL (positions (leaf s)) (startBit s) (spanWidth s) with
              | Some base =>
                  Some (symbolKey sym, N.shiftl (lowOnes (N.pos (spanWidth s))) base)
              | None => None
              end
          | None => None
          end
      | None => None
      end
  | LocalSlot _ => None
  end.

Lemma classifySeg_apart_iff ix s1 s2 k1 m1 k2 m2 :
  classifySeg ix s1 = Some (k1, m1) ->
  classifySeg ix s2 = Some (k2, m2) ->
  apartb s1 s2 = (if Pos.eqb k1 k2 then N.eqb (N.land m1 m2) 0%N else true).
Proof.
  intros H1 H2. unfold classifySeg in H1, H2.
  destruct (slot (leaf s1)) as [sym1|] eqn:SL1; [|discriminate].
  destruct (slot (leaf s2)) as [sym2|] eqn:SL2; [|discriminate].
  destruct (ixSymbol ix sym1) as [d1|] eqn:D1; [|discriminate].
  destruct (ixSymbol ix sym2) as [d2|] eqn:D2; [|discriminate].
  destruct (ixShape ix (symbol_type d1)) as [l1|] eqn:L1; [|discriminate].
  destruct (ixShape ix (symbol_type d2)) as [l2|] eqn:L2; [|discriminate].
  destruct (laneBaseOffset l1 (positions (leaf s1)) (startBit s1) (spanWidth s1)) as [b1|] eqn:B1; [|discriminate].
  destruct (laneBaseOffset l2 (positions (leaf s2)) (startBit s2) (spanWidth s2)) as [b2|] eqn:B2; [|discriminate].
  injection H1 as <- <-. injection H2 as <- <-.
  unfold apartb, sameLeaf, sameSlot. rewrite SL1, SL2.
  destruct (symbol_id_eq_dec sym1 sym2) as [<-|Dsym].
  - rewrite Pos.eqb_refl.
    assert (d1 = d2) by congruence. subst d2.
    assert (l1 = l2) by congruence. subst l2.
    apply eq_true_iff_eq. rewrite rangeMasks_disjoint_iff.
    destruct (list_eq_dec Nat.eq_dec (positions (leaf s1)) (positions (leaf s2))) as [Ep|Np].
    + cbn [andb]. rewrite Ep in B1.
      pose proof (laneBaseOffset_same_path l1 _ _ _ _ _ _ _ B1 B2) as Diff.
      unfold bitLimit. rewrite Bool.orb_true_iff, !Z.leb_le. lia.
    + cbn [andb].
      pose proof (laneBaseOffset_diff_path_disjoint l1 _ _ _ _ _ _ _ _ Np B1 B2) as Disj.
      tauto.
  - assert (Pk : Pos.eqb (symbolKey sym1) (symbolKey sym2) = false).
    { destruct (Pos.eqb (symbolKey sym1) (symbolKey sym2)) eqn:E; [|reflexivity].
      apply Pos.eqb_eq, symbolKey_inj in E. contradiction. }
    rewrite Pk. reflexivity.
Qed.

Definition lookupKeyMask (m : PositiveMap.t N) (k : positive) : N :=
  match PositiveMap.find k m with Some x => x | None => 0%N end.

Definition addKeyMask (m : PositiveMap.t N) (km : positive * N) : PositiveMap.t N :=
  let '(k, bits) := km in
  PositiveMap.add k (N.lor bits (lookupKeyMask m k)) m.

Definition addGroupMasks (m : PositiveMap.t N) (g : list (positive * N)) : PositiveMap.t N :=
  fold_left addKeyMask g m.

Definition groupDisjointFrom (seen : PositiveMap.t N) (g : list (positive * N)) : bool :=
  forallb (fun km => N.eqb (N.land (lookupKeyMask seen (fst km)) (snd km)) 0%N) g.

Fixpoint disjointMaskGroupsGo (seen : PositiveMap.t N) (gs : list (list (positive * N))) : bool :=
  match gs with
  | [] => true
  | g :: rest =>
      groupDisjointFrom seen g && disjointMaskGroupsGo (addGroupMasks seen g) rest
  end.

Definition disjointMaskGroups (gs : list (list (positive * N))) : bool :=
  disjointMaskGroupsGo (PositiveMap.empty N) gs.

Lemma lookupKeyMask_addGroupMasks g m k :
  lookupKeyMask (addGroupMasks m g) k =
  N.lor (lookupKeyMask m k)
    (fold_right (fun km acc => if Pos.eqb (fst km) k then N.lor (snd km) acc else acc) 0%N g).
Proof.
  revert m. induction g as [|[j b] rest IH]; intro m; cbn [addGroupMasks fold_left fold_right fst snd].
  - symmetry; apply N.lor_0_r.
  - change (fold_left addKeyMask rest (addKeyMask m (j, b)))
      with (addGroupMasks (addKeyMask m (j, b)) rest).
    rewrite IH. unfold addKeyMask, lookupKeyMask.
    destruct (Pos.eqb j k) eqn:E.
    + apply Pos.eqb_eq in E. subst j. rewrite PositiveMap.gss.
      apply N.bits_inj; intro i; rewrite !N.lor_spec.
      destruct (N.testbit b i), (N.testbit (match PositiveMap.find k m with Some x => x | None => 0%N end) i),
        (N.testbit _ i); reflexivity.
    + assert (Ne : j <> k) by (intro Eq; subst; rewrite Pos.eqb_refl in E; discriminate).
      rewrite PositiveMap.gso by congruence. reflexivity.
Qed.

Lemma land_lor_zero a b c :
  N.eqb (N.land (N.lor a b) c) 0%N = N.eqb (N.land a c) 0%N && N.eqb (N.land b c) 0%N.
Proof.
  apply eq_true_iff_eq. rewrite andb_true_iff, !N.eqb_eq. split.
  - intro H. split; apply N.bits_inj; intro i; rewrite N.land_spec, N.bits_0;
      pose proof (f_equal (fun x => N.testbit x i) H) as E;
      cbn beta in E; rewrite N.land_spec, N.lor_spec, N.bits_0 in E;
      destruct (N.testbit a i), (N.testbit b i), (N.testbit c i); cbn in *; congruence.
  - intros [H1 H2]. apply N.bits_inj; intro i.
    rewrite N.land_spec, N.lor_spec, N.bits_0.
    pose proof (f_equal (fun x => N.testbit x i) H1) as E1.
    pose proof (f_equal (fun x => N.testbit x i) H2) as E2.
    cbn beta in E1, E2. rewrite N.land_spec, N.bits_0 in E1, E2.
    destruct (N.testbit a i), (N.testbit b i), (N.testbit c i); cbn in *; congruence.
Qed.

Lemma forallb_andb_split {A} (p q : A -> bool) xs :
  forallb (fun x => p x && q x) xs = forallb p xs && forallb q xs.
Proof.
  induction xs; cbn; [reflexivity|]. rewrite IHxs.
  destruct (p a), (q a), (forallb p xs), (forallb q xs); reflexivity.
Qed.

Lemma groupDisjointFrom_addGroupMasks g1 g2 m :
  groupDisjointFrom (addGroupMasks m g1) g2 =
  groupDisjointFrom m g2 &&
  forallb (fun km1 => forallb (fun km2 =>
    if Pos.eqb (fst km1) (fst km2) then N.eqb (N.land (snd km1) (snd km2)) 0%N else true) g2) g1.
Proof.
  unfold groupDisjointFrom.
  assert (Hkey : forall (km : positive * N),
    N.eqb (N.land (lookupKeyMask (addGroupMasks m g1) (fst km)) (snd km)) 0%N =
    N.eqb (N.land (lookupKeyMask m (fst km)) (snd km)) 0%N &&
    forallb (fun km1 => if Pos.eqb (fst km1) (fst km)
      then N.eqb (N.land (snd km1) (snd km)) 0%N else true) g1).
  { intros [k2 b2]. cbn [fst snd]. rewrite lookupKeyMask_addGroupMasks, land_lor_zero.
    f_equal. induction g1 as [|[k1 b1] rest IH]; cbn [fold_right forallb fst snd].
    - rewrite N.land_0_l, N.eqb_refl. reflexivity.
    - destruct (Pos.eqb k1 k2).
      + rewrite land_lor_zero, IH. reflexivity.
      + exact IH. }
  transitivity (forallb (fun km2 =>
    N.eqb (N.land (lookupKeyMask m (fst km2)) (snd km2)) 0%N &&
    forallb (fun km1 => if Pos.eqb (fst km1) (fst km2)
      then N.eqb (N.land (snd km1) (snd km2)) 0%N else true) g1) g2).
  - apply comb_forallb_ext; exact Hkey.
  - rewrite forallb_andb_split. f_equal. apply comb_forallb_exchange.
Qed.

Lemma groupDisjointFrom_empty g : groupDisjointFrom (PositiveMap.empty N) g = true.
Proof.
  unfold groupDisjointFrom. induction g as [|[k v] rest IH]; cbn; [reflexivity|].
  unfold lookupKeyMask. rewrite PositiveMap.gempty, N.land_0_l, N.eqb_refl. exact IH.
Qed.

Lemma disjointMaskGroupsGo_eq seen gs :
  disjointMaskGroupsGo seen gs =
  forallb (groupDisjointFrom seen) gs && disjointMaskGroups gs.
Proof.
  revert seen. induction gs as [|g rest IH]; intro seen;
    cbn [disjointMaskGroupsGo disjointMaskGroups]; [reflexivity|].
  rewrite IH.
  assert (Hempty : forallb (groupDisjointFrom (PositiveMap.empty N)) rest = true).
  { clear IH. induction rest as [|g' gr IHr]; cbn; [reflexivity|].
    rewrite groupDisjointFrom_empty, IHr. reflexivity. }
  assert (Hstep : forallb (groupDisjointFrom (addGroupMasks seen g)) rest =
    forallb (groupDisjointFrom seen) rest &&
    forallb (fun g2 => forallb (fun km1 => forallb (fun km2 =>
      if Pos.eqb (fst km1) (fst km2) then N.eqb (N.land (snd km1) (snd km2)) 0%N else true) g2) g) rest).
  { rewrite <- forallb_andb_split. apply comb_forallb_ext. intro g2.
    apply groupDisjointFrom_addGroupMasks. }
  assert (Hbase : disjointMaskGroupsGo (addGroupMasks (PositiveMap.empty N) g) rest =
    forallb (fun g2 => forallb (fun km1 => forallb (fun km2 =>
      if Pos.eqb (fst km1) (fst km2) then N.eqb (N.land (snd km1) (snd km2)) 0%N else true) g2) g) rest &&
    disjointMaskGroups rest).
  { rewrite IH. f_equal. apply comb_forallb_ext. intro g2.
    rewrite groupDisjointFrom_addGroupMasks, groupDisjointFrom_empty. reflexivity. }
  unfold disjointMaskGroups. cbn [disjointMaskGroupsGo].
  rewrite groupDisjointFrom_empty, Bool.andb_true_l.
  fold (disjointMaskGroups rest).
  rewrite Hstep, Hbase. cbn [forallb].
  destruct (groupDisjointFrom seen g), (forallb (groupDisjointFrom seen) rest),
    (forallb _ rest), (disjointMaskGroups rest); reflexivity.
Qed.

Lemma disjointMaskGroups_iff ix segGroups maskGroups :
  Forall2 (Forall2 (fun s km => classifySeg ix s = Some km)) segGroups maskGroups ->
  disjointMaskGroups maskGroups = disjointSegGroups segGroups.
Proof.
  intro H. induction H as [|s1 m1 sr mr Hhead Htail IH]; [reflexivity|].
  unfold disjointMaskGroups. cbn [disjointMaskGroupsGo disjointSegGroups].
  rewrite groupDisjointFrom_empty, Bool.andb_true_l, disjointMaskGroupsGo_eq.
  rewrite IH. f_equal.
  clear IH. revert Hhead. induction Htail as [|s2 m2 sr' mr' H2 _ IHT]; intro Hhead; [reflexivity|].
  cbn [forallb]. f_equal; [|exact (IHT Hhead)].
  rewrite (groupDisjointFrom_addGroupMasks m1 m2 (PositiveMap.empty N)).
  rewrite groupDisjointFrom_empty, Bool.andb_true_l.
  unfold segGroupsApart.
  clear -Hhead H2.
  induction Hhead as [|x [k1 v1] xs ms Hx _ IHx]; [reflexivity|].
  cbn [forallb]. f_equal; [|exact IHx].
  clear -Hx H2.
  induction H2 as [|y [k2 v2] ys ms2 Hy _ IHy]; [reflexivity|].
  cbn [forallb fst snd]. f_equal; [|exact IHy].
  symmetry. exact (classifySeg_apart_iff ix x y k1 v1 k2 v2 Hx Hy).
Qed.

Fixpoint classifySegList ix (ss : list Segment) : option (list (positive * N)) :=
  match ss with
  | [] => Some []
  | s :: rest =>
      match classifySeg ix s, classifySegList ix rest with
      | Some km, Some tail => Some (km :: tail)
      | _, _ => None
      end
  end.

Fixpoint classifySegGroups ix (gs : list (list Segment)) : option (list (list (positive * N))) :=
  match gs with
  | [] => Some []
  | g :: rest =>
      match classifySegList ix g, classifySegGroups ix rest with
      | Some m, Some tail => Some (m :: tail)
      | _, _ => None
      end
  end.

Lemma classifySegList_sound ix ss ms :
  classifySegList ix ss = Some ms ->
  Forall2 (fun s km => classifySeg ix s = Some km) ss ms.
Proof.
  revert ms. induction ss as [|s rest IH]; intros ms H; cbn in H.
  - injection H as <-. constructor.
  - destruct (classifySeg ix s) as [km|] eqn:C; [|discriminate].
    destruct (classifySegList ix rest) as [tail|] eqn:T; [|discriminate].
    injection H as <-. constructor; [exact C | exact (IH tail eq_refl)].
Qed.

Lemma classifySegGroups_sound ix gs ms :
  classifySegGroups ix gs = Some ms ->
  Forall2 (Forall2 (fun s km => classifySeg ix s = Some km)) gs ms.
Proof.
  revert ms. induction gs as [|g rest IH]; intros ms H; cbn in H.
  - injection H as <-. constructor.
  - destruct (classifySegList ix g) as [m|] eqn:C; [|discriminate].
    destruct (classifySegGroups ix rest) as [tail|] eqn:T; [|discriminate].
    injection H as <-. constructor; [exact (classifySegList_sound _ _ _ C) | exact (IH tail eq_refl)].
Qed.

Fixpoint collectGroupSegments (g : CombEffect) : option (list Segment) :=
  match g with
  | [] => Some []
  | w :: rest =>
      match writeSegments w, collectGroupSegments rest with
      | Done segs, Some tail => Some (segs ++ tail)
      | _, _ => None
      end
  end.

Fixpoint collectAllSegments (gs : list CombEffect) : option (list (list Segment)) :=
  match gs with
  | [] => Some []
  | g :: rest =>
      match collectGroupSegments g, collectAllSegments rest with
      | Some s, Some tail => Some (s :: tail)
      | _, _ => None
      end
  end.

Lemma collectGroupSegments_sound g segs :
  collectGroupSegments g = Some segs ->
  forall w, In w g -> exists ws, writeSegments w = Done ws /\ (forall x, In x ws -> In x segs).
Proof.
  revert segs. induction g as [|w0 rest IH]; intros segs H w InW; [contradiction|].
  cbn in H. destruct (writeSegments w0) as [s0| | | |] eqn:W0; try discriminate.
  destruct (collectGroupSegments rest) as [tail|] eqn:T; [|discriminate].
  injection H as <-. destruct InW as [<-|InR].
  - exists s0. split; [exact W0 | intros x Ix; apply in_or_app; now left].
  - destruct (IH tail eq_refl w InR) as [ws [Ws Sub]].
    exists ws. split; [exact Ws | intros x Ix; apply in_or_app; right; exact (Sub x Ix)].
Qed.

Lemma collectGroupSegments_complete g segs x :
  collectGroupSegments g = Some segs ->
  In x segs -> exists w ws, In w g /\ writeSegments w = Done ws /\ In x ws.
Proof.
  revert segs. induction g as [|w0 rest IH]; intros segs H Ix; cbn in H.
  - injection H as <-. contradiction.
  - destruct (writeSegments w0) as [s0| | | |] eqn:W0; try discriminate.
    destruct (collectGroupSegments rest) as [tail|] eqn:T; [|discriminate].
    injection H as <-. apply in_app_or in Ix as [I0|IR].
    + exists w0, s0. split; [now left | split; [exact W0 | exact I0]].
    + destruct (IH tail eq_refl IR) as [w [ws [Iw [Ws Ix']]]]. exists w, ws. split; [now right | auto].
Qed.

Lemma segGroupsApart_iff g1 g2 s1 s2 :
  (forall w, In w g1 -> write_path w = write_path w) ->
  (forall w1 w2, In w1 g1 -> In w2 g2 -> write_path w1 = write_path w2) ->
  collectGroupSegments g1 = Some s1 ->
  collectGroupSegments g2 = Some s2 ->
  segGroupsApart s1 s2 = effectsApart g1 g2.
Proof.
  intros _ Hsame C1 C2. apply eq_true_iff_eq.
  unfold segGroupsApart, effectsApart. rewrite !forallb_forall. split.
  - intros H w1 Iw1. rewrite forallb_forall. intros w2 Iw2.
    unfold writesApart.
    destruct (list_eq_dec instance_id_eq_dec (write_path w1) (write_path w2)) as [_|N];
      [|exfalso; exact (N (Hsame w1 w2 Iw1 Iw2))].
    destruct (collectGroupSegments_sound g1 s1 C1 w1 Iw1) as [ws1 [W1 Sub1]].
    destruct (collectGroupSegments_sound g2 s2 C2 w2 Iw2) as [ws2 [W2 Sub2]].
    rewrite W1, W2. apply forallb_forall. intros x Ix. apply forallb_forall. intros y Iy.
    specialize (H x (Sub1 x Ix)). rewrite forallb_forall in H. exact (H y (Sub2 y Iy)).
  - intros H x Ix. rewrite forallb_forall. intros y Iy.
    destruct (collectGroupSegments_complete g1 s1 x C1 Ix) as [w1 [ws1 [Iw1 [W1 Ix1]]]].
    destruct (collectGroupSegments_complete g2 s2 y C2 Iy) as [w2 [ws2 [Iw2 [W2 Iy2]]]].
    specialize (H w1 Iw1). rewrite forallb_forall in H. specialize (H w2 Iw2).
    unfold writesApart in H.
    destruct (list_eq_dec instance_id_eq_dec (write_path w1) (write_path w2)) as [_|N];
      [|exfalso; exact (N (Hsame w1 w2 Iw1 Iw2))].
    rewrite W1, W2 in H. rewrite forallb_forall in H. specialize (H x Ix1).
    rewrite forallb_forall in H. exact (H y Iy2).
Qed.

Lemma collectGroupSegments_none_false g1 g2 :
  g1 <> [] -> g2 <> [] ->
  (forall w1 w2, In w1 g1 -> In w2 g2 -> write_path w1 = write_path w2) ->
  collectGroupSegments g1 = None ->
  effectsApart g1 g2 = false.
Proof.
  intros Hne1 Hne2 Hsame Hnone.
  destruct g2 as [|w2 r2]; [contradiction|].
  assert (Ex : exists w1, In w1 g1 /\ match writeSegments w1 with Done _ => False | _ => True end).
  { clear Hne1 Hne2 Hsame. induction g1 as [|w rest IH]; [discriminate|].
    cbn in Hnone. destruct (writeSegments w) eqn:W.
    - destruct (collectGroupSegments rest) eqn:R; [discriminate|].
      destruct (IH eq_refl) as [w1 [I1 F1]]. exists w1. split; [now right | exact F1].
    - exists w. split; [now left | rewrite W; exact I].
    - exists w. split; [now left | rewrite W; exact I].
    - exists w. split; [now left | rewrite W; exact I].
    - exists w. split; [now left | rewrite W; exact I]. }
  destruct Ex as [w1 [Iw1 Fail1]].
  destruct (effectsApart g1 (w2 :: r2)) eqn:E; [|reflexivity].
  unfold effectsApart in E. rewrite forallb_forall in E.
  specialize (E w1 Iw1). rewrite forallb_forall in E. specialize (E w2 (or_introl eq_refl)).
  unfold writesApart in E.
  destruct (list_eq_dec instance_id_eq_dec (write_path w1) (write_path w2)) as [_|N];
    [|exfalso; exact (N (Hsame w1 w2 Iw1 (or_introl eq_refl)))].
  destruct (writeSegments w1); [contradiction | discriminate..].
Qed.

Definition checkPathGroups (ix : DesignIndex) (gs : list CombEffect) : bool :=
  match gs with
  | [] | [_] => true
  | _ =>
      match collectAllSegments gs with
      | None => false
      | Some segGroups =>
          match classifySegGroups ix segGroups with
          | Some maskGroups => disjointMaskGroups maskGroups
          | None => disjointSegGroups segGroups
          end
      end
  end.

Lemma checkPathGroups_eq ix gs :
  (forall g, In g gs -> g <> []) ->
  (forall g1 g2 w1 w2, In g1 gs -> In g2 gs -> In w1 g1 -> In w2 g2 -> write_path w1 = write_path w2) ->
  checkPathGroups ix gs = disjointEffects gs.
Proof.
  intros Hne Hsame. destruct gs as [|g1 [|g2 rest]]; [reflexivity | reflexivity |].
  change (match collectAllSegments (g1 :: g2 :: rest) with
    | None => false
    | Some segGroups => match classifySegGroups ix segGroups with
      | Some maskGroups => disjointMaskGroups maskGroups
      | None => disjointSegGroups segGroups end end =
    disjointEffects (g1 :: g2 :: rest)).
  destruct (collectAllSegments (g1 :: g2 :: rest)) as [segGroups|] eqn:Call.
  - assert (Hdisj : match classifySegGroups ix segGroups with
      | Some maskGroups => disjointMaskGroups maskGroups
      | None => disjointSegGroups segGroups end = disjointSegGroups segGroups).
    { destruct (classifySegGroups ix segGroups) as [maskGroups|] eqn:Cl; [|reflexivity].
      exact (disjointMaskGroups_iff ix segGroups maskGroups (classifySegGroups_sound _ _ _ Cl)). }
    rewrite Hdisj. clear Hdisj.
    remember (g1 :: g2 :: rest) as gs' eqn:Hgs'.
    clear g1 g2 rest Hgs' Hne.
    revert segGroups Call. induction gs' as [|g gr IH]; intros segGroups Call; cbn in Call.
    + injection Call as <-. reflexivity.
    + destruct (collectGroupSegments g) as [sg|] eqn:Cg; [|discriminate].
      destruct (collectAllSegments gr) as [sgr|] eqn:Cgr; [|discriminate].
      injection Call as <-. cbn [disjointSegGroups disjointEffects].
      f_equal.
      * clear IH. revert sgr Cgr. induction gr as [|g' gr' IHr]; intros sgr Cgr; cbn in Cgr;
          [injection Cgr as <-; reflexivity|].
        destruct (collectGroupSegments g') as [sg'|] eqn:Cg'; [|discriminate].
        destruct (collectAllSegments gr') as [sgr'|] eqn:Cgr'; [|discriminate].
        injection Cgr as <-. cbn [forallb]. f_equal.
        -- exact (segGroupsApart_iff g g' sg sg' (fun _ _ => eq_refl)
             (fun w1 w2 Iw1 Iw2 => Hsame g g' w1 w2 (or_introl eq_refl) (or_intror (or_introl eq_refl)) Iw1 Iw2)
             Cg Cg').
        -- apply IHr.
           ++ intros a b w1 w2 Ia Ib. apply Hsame; [destruct Ia as [<-|Ia]; [now left | right; now right] | destruct Ib as [<-|Ib]; [now left | right; now right]].
           ++ reflexivity.
      * apply IH.
        -- intros a b w1 w2 Ia Ib. apply Hsame; now right.
        -- reflexivity.
  - remember (g1 :: g2 :: rest) as gs' eqn:Hgs'.
    assert (Hlen : 2 <= List.length gs') by (subst; cbn; lia).
    clear g1 g2 rest Hgs'.
    symmetry.
    assert (Hfail : exists g, In g gs' /\ collectGroupSegments g = None).
    { clear Hne Hsame Hlen. induction gs' as [|g gr IH]; [discriminate|].
      cbn in Call. destruct (collectGroupSegments g) eqn:Cg.
      - destruct (collectAllSegments gr) eqn:Cgr; [discriminate|].
        destruct (IH eq_refl) as [g' [Ig' F']]. exists g'. split; [now right | exact F'].
      - exists g. split; [now left | exact Cg]. }
    destruct Hfail as [gf [Igf Fgf]].
    clear Call.
    revert Hne Hsame Hlen Igf. induction gs' as [|g gr IH]; intros Hne Hsame Hlen Igf; [cbn in Hlen; lia|].
    cbn [disjointEffects]. destruct Igf as [Eq|Ir].
    + subst g. destruct gr as [|g2 gr']; [cbn in Hlen; lia|].
      cbn [forallb].
      rewrite (collectGroupSegments_none_false gf g2 (Hne gf (or_introl eq_refl))
        (Hne g2 (or_intror (or_introl eq_refl)))
        (fun w1 w2 => Hsame gf g2 w1 w2 (or_introl eq_refl) (or_intror (or_introl eq_refl))) Fgf).
      reflexivity.
    + destruct gr as [|g2 gr']; [contradiction|].
      destruct (disjointEffects (g2 :: gr')) eqn:Dr.
      * destruct gr' as [|g3 gr'']; [cbn in Ir; destruct Ir as [Eq|[]]; subst g2|].
        -- cbn [forallb].
           assert (Sym : effectsApart g gf = effectsApart gf g) by apply comb_effectsApart_sym.
           rewrite Sym.
           rewrite (collectGroupSegments_none_false gf g (Hne gf (or_intror (or_introl eq_refl)))
             (Hne g (or_introl eq_refl))
             (fun w1 w2 => Hsame gf g w1 w2 (or_intror (or_introl eq_refl)) (or_introl eq_refl)) Fgf).
           reflexivity.
        -- exfalso. apply Bool.diff_true_false. apply IH.
           ++ intros g' Ig'. apply Hne. now right.
           ++ intros a b w1 w2 Ia Ib. apply Hsame; now right.
           ++ cbn. lia.
           ++ exact Ir.
      * apply Bool.andb_false_r.
Qed.

Definition insertGroupWrite (gid : nat) (t : PathNode (list (nat * CombEffect))) (w : ScopedWrite)
    : PathNode (list (nat * CombEffect)) :=
  pathTrieUpdate (write_path w) (fun cur =>
    match cur with
    | Some ((g, ws) :: rest) =>
        if Nat.eqb g gid then (g, w :: ws) :: rest
        else (gid, [w]) :: (g, ws) :: rest
    | Some [] => [(gid, [w])]
    | None => [(gid, [w])]
    end) t.

Definition insertGroup (gid : nat) (t : PathNode (list (nat * CombEffect))) (g : CombEffect)
    : PathNode (list (nat * CombEffect)) :=
  fold_left (insertGroupWrite gid) g t.

Fixpoint buildPathGroups (gid : nat) (t : PathNode (list (nat * CombEffect))) (es : list CombEffect)
    : PathNode (list (nat * CombEffect)) :=
  match es with
  | [] => t
  | g :: rest => buildPathGroups (S gid) (insertGroup gid t g) rest
  end.

Definition indexedDisjointEffects (ix : DesignIndex) (es : list CombEffect) : bool :=
  match es with
  | [] | [_] => true
  | _ =>
      let trie := buildPathGroups 0 emptyPathNode es in
      pathTrieAll (fun entries =>
        match entries with
        | _ :: _ :: _ => checkPathGroups ix (map snd entries)
        | _ => true
        end) trie
  end.

Definition TrieMatches (p_es : list CombEffect) (curGid : nat) (curPrefix : CombEffect)
    (t : PathNode (list (nat * CombEffect))) : Prop :=
  forall p,
    let entries := match pathTrieFind p t with Some xs => xs | None => [] end in
    Forall (fun e => fst e <= curGid /\ snd e <> [] /\
      (forall w, In w (snd e) -> write_path w = p)) entries /\
    (match entries with
     | [] => True
     | (hd_g, _) :: rest => hd_g <= curGid /\
         Forall (fun e => fst e < hd_g) rest /\
         StronglySorted (fun a b => fst b < fst a) rest
     end) /\
    (forall i w,
      (exists ws, In (i, ws) entries /\ In w ws) <->
      ((i < curGid /\ exists g, nth_error p_es i = Some g /\ In w g /\ write_path w = p) \/
       (i = curGid /\ In w curPrefix /\ write_path w = p))).

Lemma TrieMatches_insertGroupWrite es gid prefix t w :
  TrieMatches es gid prefix t ->
  TrieMatches es gid (w :: prefix) (insertGroupWrite gid t w).
Proof.
  intro Ht. intro p.
  specialize (Ht p).
  cbv zeta in Ht |- *.
  unfold insertGroupWrite.
  destruct (list_eq_dec instance_id_eq_dec (write_path w) p) as [Ep|Np].
  - subst p. rewrite pathTrieFind_update_eq.
    destruct (pathTrieFind (write_path w) t) as [entries|] eqn:F.
    + destruct Ht as [Hfa [Hord Hiff]].
      destruct entries as [|[g ws] rest]; cbn [List.length].
      * split; [constructor; [cbn [fst snd]; split; [lia | split; [discriminate | intros x [<-|[]]; reflexivity]] | constructor] |].
        split; [split; [lia | split; [constructor | constructor]] |].
        intros i x. split.
        -- intros [xs [[E|[]] Ix]]. injection E as <- <-.
           destruct Ix as [<-|[]]. right. split; [reflexivity | split; [now left | reflexivity]].
        -- intros [[Hi [g' [N [Ig' Hpw]]]] | [-> [[<-|Hp] Hpw]]].
           ++ destruct (proj2 (Hiff i x) (or_introl (conj Hi (ex_intro _ g' (conj N (conj Ig' Hpw)))))) as [? [[] _]].
           ++ exists [w]. split; [now left | now left].
           ++ destruct (proj2 (Hiff gid x) (or_intror (conj eq_refl (conj Hp Hpw)))) as [xs [Ixs _]].
              contradiction.
      * destruct (Nat.eqb g gid) eqn:Eq.
        -- apply Nat.eqb_eq in Eq. subst g.
           inversion Hfa as [|? ? Hg Hrest]; subst.
           split; [constructor; [cbn [fst snd]; split; [lia | split; [discriminate | intros x [<-|Ix]; [reflexivity | exact (proj2 (proj2 Hg) x Ix)]]] | exact Hrest] |].
           split; [exact Hord |].
           intros i x. split.
           ++ intros [xs [[E|Ir] Ix]].
              ** injection E as <- <-. destruct Ix as [<-|Iws].
                 --- right. split; [reflexivity | split; [now left | reflexivity]].
                 --- assert (Ex : exists xs0, In (gid, xs0) ((gid, ws) :: rest) /\ In x xs0)
                       by (exists ws; split; [now left | exact Iws]).
                     apply Hiff in Ex as [L | [E' [Hp Hpw]]];
                       [left; exact L | right; split; [exact E' | split; [now right | exact Hpw]]].
              ** assert (Ex : exists xs0, In (i, xs0) ((gid, ws) :: rest) /\ In x xs0)
                   by (exists xs; split; [now right | exact Ix]).
                 apply Hiff in Ex as [L | [E' [Hp Hpw]]];
                   [left; exact L | right; split; [exact E' | split; [now right | exact Hpw]]].
           ++ intros [L | [-> [[<-|Hp] Hpw]]].
              ** destruct (proj2 (Hiff i x) (or_introl L)) as [xs [[E|Ir] Ix]].
                 --- injection E as <- <-. exists (w :: ws). split; [now left | now right].
                 --- exists xs. split; [now right | exact Ix].
              ** exists (w :: ws). split; [now left | now left].
              ** destruct (proj2 (Hiff gid x) (or_intror (conj eq_refl (conj Hp Hpw)))) as [xs [[E|Ir] Ix]].
                 --- injection E as <-. exists (w :: ws). split; [now left | now right].
                 --- exists xs. split; [now right | exact Ix].
        -- apply Nat.eqb_neq in Eq.
           destruct Hord as [Hle [Hlt Hss]].
           assert (Hg_lt : g < gid) by lia.
           split; [constructor; [cbn [fst snd]; split; [lia | split; [discriminate | intros x [<-|[]]; reflexivity]] | exact Hfa] |].
           split.
           ++ split; [lia|]. split.
              ** constructor; [cbn; exact Hg_lt|].
                 eapply Forall_impl; [|exact Hlt]. intros e He; cbn in *; lia.
              ** constructor; [exact Hss | exact Hlt].
           ++ intros i x. split.
              ** intros [xs [[E|Ir] Ix]].
                 --- injection E as <- <-. destruct Ix as [<-|[]].
                     right. split; [reflexivity | split; [now left | reflexivity]].
                 --- destruct (proj1 (Hiff i x) (ex_intro _ xs (conj Ir Ix))) as [L | [E' [Hp Hpw]]];
                       [left; exact L | right; split; [exact E' | split; [now right | exact Hpw]]].
              ** intros [L | [-> [[<-|Hp] Hpw]]].
                 --- destruct (proj2 (Hiff i x) (or_introl L)) as [xs [Ixs Ix]]. exists xs. split; [now right | exact Ix].
                 --- exists [w]. split; [now left | now left].
                 --- destruct (proj2 (Hiff gid x) (or_intror (conj eq_refl (conj Hp Hpw)))) as [xs [Ixs Ix]].
                     exists xs. split; [now right | exact Ix].
    + destruct Ht as [_ [_ Hiff]].
      split; [constructor; [cbn [fst snd]; split; [lia | split; [discriminate | intros x [<-|[]]; reflexivity]] | constructor] |].
      split; [split; [lia | split; [constructor | constructor]] |].
      intros i x. split.
      * intros [xs [[E|[]] Ix]]. injection E as <- <-. destruct Ix as [<-|[]].
        right. split; [reflexivity | split; [now left | reflexivity]].
      * intros [L | [-> [[<-|Hp] Hpw]]].
        -- destruct (proj2 (Hiff i x) (or_introl L)) as [xs [[] _]].
        -- exists [w]. split; [now left | now left].
        -- destruct (proj2 (Hiff gid x) (or_intror (conj eq_refl (conj Hp Hpw)))) as [xs [[] _]].
  - rewrite pathTrieFind_update_ne by exact Np.
    destruct Ht as [Hfa [Hord Hiff]].
    split; [exact Hfa |]. split; [exact Hord |].
    intros i x. rewrite Hiff. split.
    + intros [L | [-> [Hp Hpw]]]; [left; exact L | right; split; [reflexivity | split; [now right | exact Hpw]]].
    + intros [L | [-> [[<-|Hp] Hpw]]]; [left; exact L | exfalso; exact (Np Hpw) | right; split; [reflexivity | split; [exact Hp | exact Hpw]]].
Qed.

Lemma TrieMatches_advance es gid g t :
  nth_error es gid = Some g ->
  TrieMatches es gid g t ->
  TrieMatches es (S gid) [] t.
Proof.
  intros Hnth Ht p. specialize (Ht p). cbv zeta in Ht |- *.
  destruct Ht as [Hfa [Hord Hiff]].
  split; [eapply Forall_impl; [|exact Hfa]; intros e [H1 H2]; split; [lia | exact H2] |].
  split.
  - destruct (match pathTrieFind p t with Some xs => xs | None => [] end) as [|[hg ws] rest];
      [exact I | destruct Hord as [H1 [H2 H3]]; split; [lia | split; [exact H2 | exact H3]]].
  - intros i x. rewrite Hiff. split.
    + intros [[Hi Hg] | [-> [Ig Hp]]].
      * left. split; [lia | exact Hg].
      * left. split; [lia | exists g; auto].
    + intros [[Hi [g' [N [Ig' Hp]]]] | [_ [[] _]]].
      destruct (Nat.eq_dec i gid) as [<-|D].
      * right. rewrite Hnth in N. injection N as <-. auto.
      * left. split; [lia | exists g'; auto].
Qed.

Lemma buildPathGroups_matches es_all es_rem gid t :
  (forall k g, nth_error es_rem k = Some g -> nth_error es_all (gid + k) = Some g) ->
  TrieMatches es_all gid [] t ->
  TrieMatches es_all (gid + List.length es_rem) [] (buildPathGroups gid t es_rem).
Proof.
  revert gid t. induction es_rem as [|g rest IH]; intros gid t Hnth Ht; cbn [buildPathGroups List.length].
  - rewrite Nat.add_0_r. exact Ht.
  - assert (Hg : nth_error es_all gid = Some g)
      by (replace gid with (gid + 0) by lia; exact (Hnth 0 g eq_refl)).
    assert (Hins : TrieMatches es_all gid (rev g) (insertGroup gid t g)).
    { unfold insertGroup.
      assert (Hfold : forall (xs acc : CombEffect) (tr : PathNode (list (nat * CombEffect))),
        TrieMatches es_all gid acc tr ->
        TrieMatches es_all gid (rev_append xs acc) (fold_left (insertGroupWrite gid) xs tr)).
      { intro xs. induction xs as [|x xr IHx]; intros acc tr Htr; cbn; [exact Htr|].
        apply IHx. exact (TrieMatches_insertGroupWrite es_all gid acc tr x Htr). }
      rewrite rev_alt. exact (Hfold g [] t Ht). }
    assert (Hins' : TrieMatches es_all gid g (insertGroup gid t g)).
    { intro p. specialize (Hins p). cbv zeta in Hins |- *.
      destruct Hins as [H1 [H2 H3]]. split; [exact H1 |]. split; [exact H2 |].
      intros i x. rewrite H3. split; intros [L | [-> [Ix Hp]]];
        [left; exact L | right; split; [reflexivity | split; [exact (proj2 (in_rev _ _) Ix) | exact Hp]] |
         left; exact L | right; split; [reflexivity | split; [exact (proj1 (in_rev _ _) Ix) | exact Hp]]]. }
    pose proof (TrieMatches_advance es_all gid g _ Hg Hins') as Hnext.
    replace (gid + S (List.length rest)) with (S gid + List.length rest) by lia.
    apply IH; [|exact Hnext].
    intros k g'. replace (S gid + k) with (gid + S k) by lia. exact (Hnth (S k) g').
Qed.

Lemma entries_nodup_fst {A} (xs : list (nat * A)) :
  (match xs with
   | [] => True
   | (hd_g, _) :: rest =>
       Forall (fun e => fst e < hd_g) rest /\ StronglySorted (fun a b => fst b < fst a) rest
   end) ->
  NoDup (map fst xs).
Proof.
  induction xs as [|[g ws] rest IH]; cbn [map]; [constructor|].
  intros [Hlt Hss]. constructor.
  - intro InM. apply in_map_iff in InM as [[g' ws'] [Eq InR]]. cbn in Eq. subst g'.
    rewrite Forall_forall in Hlt. specialize (Hlt (g, ws') InR). cbn in Hlt. lia.
  - apply IH. destruct rest as [|[g2 ws2] rest']; [exact I|].
    inversion Hss as [|? ? HS HF]; subst. split; [exact HF | exact HS].
Qed.

Lemma disjointEffects_iff_pairwise es :
  disjointEffects es = true <->
  forall i j gi gj w1 w2,
    i < j -> nth_error es i = Some gi -> nth_error es j = Some gj ->
    In w1 gi -> In w2 gj -> writesApart w1 w2 = true.
Proof.
  induction es as [|e rest IH]; cbn [disjointEffects].
  - split; [intros _ i j gi gj w1 w2 _ N; destruct i; discriminate | auto].
  - rewrite andb_true_iff, IH. split.
    + intros [Hhead Htail] i j gi gj w1 w2 Hij Ni Nj Iw1 Iw2.
      destruct i as [|i'], j as [|j']; [lia | | lia |].
      * cbn in Ni, Nj. injection Ni as <-.
        assert (Igj : In gj rest) by (eapply nth_error_In; exact Nj).
        rewrite forallb_forall in Hhead. specialize (Hhead gj Igj).
        unfold effectsApart in Hhead. rewrite forallb_forall in Hhead.
        specialize (Hhead w1 Iw1). rewrite forallb_forall in Hhead. exact (Hhead w2 Iw2).
      * cbn in Ni, Nj. exact (Htail i' j' gi gj w1 w2 ltac:(lia) Ni Nj Iw1 Iw2).
    + intro H. split.
      * rewrite forallb_forall. intros gj Igj.
        apply In_nth_error in Igj as [j' Nj].
        unfold effectsApart. rewrite forallb_forall. intros w1 Iw1.
        rewrite forallb_forall. intros w2 Iw2.
        exact (H 0 (S j') e gj w1 w2 (Nat.lt_0_succ j') eq_refl Nj Iw1 Iw2).
      * intros i j gi gj w1 w2 Hij Ni Nj Iw1 Iw2.
        exact (H (S i) (S j) gi gj w1 w2 ltac:(lia) Ni Nj Iw1 Iw2).
Qed.

Theorem indexedDisjointEffects_eq d es :
  indexedDisjointEffects (indexDesign d) es = disjointEffects es.
Proof.
  destruct es as [|e1 [|e2 rest]]; [reflexivity | reflexivity |].
  set (es := e1 :: e2 :: rest).
  change (pathTrieAll (fun entries =>
    match entries with
    | _ :: _ :: _ => checkPathGroups (indexDesign d) (map snd entries)
    | _ => true end) (buildPathGroups 0 emptyPathNode es) = disjointEffects es).
  assert (Ht : TrieMatches es (List.length es) [] (buildPathGroups 0 emptyPathNode es)).
  { change (List.length es) with (0 + List.length es).
    apply buildPathGroups_matches.
    - intros k g N. exact N.
    - intro p. rewrite pathTrieFind_empty. cbn.
      split; [constructor|]. split; [exact I|].
      intros i w. split; [intros [ws [[] _]] | intros [[? _] | [_ [[] _]]]; lia]. }
  apply eq_true_iff_eq.
  rewrite pathTrieAll_spec, disjointEffects_iff_pairwise. split.
  - intros Hpath i j gi gj w1 w2 Hij Ni Nj Iw1 Iw2.
    destruct (list_eq_dec instance_id_eq_dec (write_path w1) (write_path w2)) as [Ep|Np];
      [|unfold writesApart; destruct list_eq_dec; [contradiction | reflexivity]].
    set (p := write_path w1).
    specialize (Ht p). cbv zeta in Ht. destruct Ht as [Hfa [Hord Hiff]].
    assert (Ex1 : exists ws1, In (i, ws1) (match pathTrieFind p (buildPathGroups 0 emptyPathNode es) with Some xs => xs | None => [] end) /\ In w1 ws1).
    { apply Hiff. left. split; [apply nth_error_Some; congruence | exists gi; auto]. }
    assert (Ex2 : exists ws2, In (j, ws2) (match pathTrieFind p (buildPathGroups 0 emptyPathNode es) with Some xs => xs | None => [] end) /\ In w2 ws2).
    { apply Hiff. left. split; [apply nth_error_Some; congruence | exists gj; split; [exact Nj | split; [exact Iw2 | symmetry; exact Ep]]]. }
    destruct Ex1 as [ws1 [I1 Iw1']]. destruct Ex2 as [ws2 [I2 Iw2']].
    destruct (pathTrieFind p (buildPathGroups 0 emptyPathNode es)) as [entries|] eqn:Fp; [|contradiction].
    destruct entries as [|a [|b ents]].
    + contradiction.
    + destruct I1 as [E1|[]]; destruct I2 as [E2|[]]. assert (i = j) by congruence. lia.
    + specialize (Hpath p (a :: b :: ents) Fp).
      rewrite checkPathGroups_eq in Hpath.
      * rewrite disjointEffects_iff_pairwise in Hpath.
        apply In_nth_error in I1 as [k1 Nk1]. apply In_nth_error in I2 as [k2 Nk2].
        assert (Hk_ne : k1 <> k2) by (intro Eq; subst; rewrite Nk1 in Nk2; assert (i = j) by congruence; lia).
        destruct (proj1 (Nat.lt_gt_cases k1 k2) Hk_ne) as [Lt|Gt].
        -- exact (Hpath k1 k2 ws1 ws2 w1 w2 Lt ltac:(rewrite nth_error_map, Nk1; reflexivity)
             ltac:(rewrite nth_error_map, Nk2; reflexivity) Iw1' Iw2').
        -- rewrite comb_writesApart_sym.
           exact (Hpath k2 k1 ws2 ws1 w2 w1 Gt ltac:(rewrite nth_error_map, Nk2; reflexivity)
             ltac:(rewrite nth_error_map, Nk1; reflexivity) Iw2' Iw1').
      * intros gs Igs. apply in_map_iff in Igs as [[k xs] [<- Ikx]].
        rewrite Forall_forall in Hfa. exact (proj1 (proj2 (Hfa (k, xs) Ikx))).
      * intros ga gb wa wb Iga Igb Iwa Iwb.
        apply in_map_iff in Iga as [[ka xsa] [<- Ika]].
        apply in_map_iff in Igb as [[kb xsb] [<- Ikb]].
        rewrite Forall_forall in Hfa.
        rewrite (proj2 (proj2 (Hfa (ka, xsa) Ika)) wa Iwa).
        rewrite (proj2 (proj2 (Hfa (kb, xsb) Ikb)) wb Iwb). reflexivity.
  - intros Hpair p entries Fp.
    destruct entries as [|a [|b ents]]; [reflexivity | reflexivity |].
    specialize (Ht p). cbv zeta in Ht. rewrite Fp in Ht.
    destruct Ht as [Hfa [Hord Hiff]].
    rewrite checkPathGroups_eq.
    + rewrite disjointEffects_iff_pairwise.
      intros k1 k2 xs1 xs2 w1 w2 Hlt N1 N2 Iw1 Iw2.
      rewrite nth_error_map in N1, N2.
      destruct (nth_error (a :: b :: ents) k1) as [[i1 ys1]|] eqn:E1; [|discriminate].
      destruct (nth_error (a :: b :: ents) k2) as [[i2 ys2]|] eqn:E2; [|discriminate].
      cbn in N1, N2. injection N1 as <-. injection N2 as <-.
      assert (I1 : In (i1, ys1) (a :: b :: ents)) by (eapply nth_error_In; exact E1).
      assert (I2 : In (i2, ys2) (a :: b :: ents)) by (eapply nth_error_In; exact E2).
      assert (Hnd : NoDup (map fst (a :: b :: ents))).
      { destruct a as [ga wsa]. apply entries_nodup_fst. destruct Hord as [_ [H1 H2]]. auto. }
      assert (Hne : i1 <> i2).
      { intro Eq. subst i2.
        pose proof (NoDup_nth_error (map fst (a :: b :: ents))) as [ND _].
        specialize (ND Hnd k1 k2).
        assert (Lk1 : k1 < List.length (map fst (a :: b :: ents)))
          by (rewrite length_map; apply nth_error_Some; congruence).
        assert (M1 : nth_error (map fst (a :: b :: ents)) k1 = Some i1) by (rewrite nth_error_map, E1; reflexivity).
        assert (M2 : nth_error (map fst (a :: b :: ents)) k2 = Some i1) by (rewrite nth_error_map, E2; reflexivity).
        specialize (ND Lk1 (eq_trans M1 (eq_sym M2))). lia. }
      destruct (proj1 (Hiff i1 w1) (ex_intro _ ys1 (conj I1 Iw1))) as [[_ [g1 [Ng1 [Ig1 _]]]] | [_ [[] _]]].
      destruct (proj1 (Hiff i2 w2) (ex_intro _ ys2 (conj I2 Iw2))) as [[_ [g2 [Ng2 [Ig2 _]]]] | [_ [[] _]]].
      destruct (proj1 (Nat.lt_gt_cases i1 i2) Hne) as [Lt|Gt].
      * exact (Hpair i1 i2 g1 g2 w1 w2 Lt Ng1 Ng2 Ig1 Ig2).
      * rewrite comb_writesApart_sym.
        exact (Hpair i2 i1 g2 g1 w2 w1 Gt Ng2 Ng1 Ig2 Ig1).
    + intros gs Igs. apply in_map_iff in Igs as [[k xs] [<- Ikx]].
      rewrite Forall_forall in Hfa. exact (proj1 (proj2 (Hfa (k, xs) Ikx))).
    + intros ga gb wa wb Iga Igb Iwa Iwb.
      apply in_map_iff in Iga as [[ka xsa] [<- Ika]].
      apply in_map_iff in Igb as [[kb xsb] [<- Ikb]].
      rewrite Forall_forall in Hfa.
      rewrite (proj2 (proj2 (Hfa (ka, xsa) Ika)) wa Iwa).
      rewrite (proj2 (proj2 (Hfa (kb, xsb) Ikb)) wb Iwb). reflexivity.
Qed.

(* ===== R2: Drop savePartialNode from hardErrors + Path-Batched Apply ===== *)

Definition indexedApplyWrite ix snap w :=
  take e <- partialNode (write_path w) snap;
  take after <- indexedStore ix e (write_address w) (write_value w);
  savePartialNode (write_path w) snap after.

Lemma indexedApplyWrite_eq d snap w :
  indexedApplyWrite (indexDesign d) snap w = applyWrite d snap w.
Proof.
  unfold indexedApplyWrite, applyWrite.
  destruct (partialNode (write_path w) snap); cbn [next]; try reflexivity.
  now rewrite indexedStore_eq.
Qed.

Fixpoint indexedApplyEffect ix snap (ws : CombEffect) :=
  match ws with
  | [] => Done snap
  | w :: rest =>
      take mid <- indexedApplyWrite ix snap w;
      indexedApplyEffect ix mid rest
  end.

Lemma indexedApplyEffect_eq d snap ws :
  indexedApplyEffect (indexDesign d) snap ws = applyEffect d snap ws.
Proof.
  revert snap. induction ws as [|w rest IH]; intro snap;
    cbn [indexedApplyEffect applyEffect]; [reflexivity|].
  rewrite indexedApplyWrite_eq.
  destruct (applyWrite d snap w); cbn [next]; try reflexivity.
  apply IH.
Qed.

Lemma valueWidth_eq_linearWidth v : valueWidth v = linearWidth v.
Proof.
  revert v. fix IH 1. intros [b|xs]; [reflexivity|].
  cbn [valueWidth linearWidth]. induction xs as [|x rest IHr]; [reflexivity|].
  cbn [fold_right]. now rewrite IH, IHr.
Qed.

Fixpoint markPiecesDirty (dirty : PositiveMap.t unit) (ps : list Piece) : PositiveMap.t unit :=
  match ps with
  | [] => dirty
  | p :: rest =>
      let dirty' := match slot (leaf (region p)) with
        | InstanceSlot s => PositiveMap.add (symbolKey s) tt dirty
        | LocalSlot _ => dirty
        end in
      markPiecesDirty dirty' rest
  end.

Definition indexedStoreAndMark ix e (dirty : PositiveMap.t unit) a v
    : Result (PartialEnv * PositiveMap.t unit) :=
  match a with
  | RootAt l k =>
      take x <- checked l v;
      let dirty' := match k with
        | InstanceSlot s => PositiveMap.add (symbolKey s) tt dirty
        | LocalSlot _ => dirty
        end in
      Done (bindFull e k x, dirty')
  | _ =>
      take ws <- prepare a v;
      take after <- indexedDeposit ix e ws;
      Done (after, markPiecesDirty dirty ws)
  end.

Lemma indexedStoreAndMark_eq ix e dirty a v :
  (take res <- indexedStoreAndMark ix e dirty a v; Done (fst res)) =
  indexedStore ix e a v.
Proof.
  destruct a; cbn [indexedStoreAndMark indexedStore].
  - destruct (checked l v); reflexivity.
  - destruct (prepare (Within l a r) v); cbn [next]; try reflexivity.
    destruct (indexedDeposit ix e l0); reflexivity.
  - destruct (prepare (Joined l a) v); cbn [next]; try reflexivity.
    destruct (indexedDeposit ix e l0); reflexivity.
Qed.

Lemma markPiecesDirty_preserves dirty ps k :
  PositiveMap.find k (markPiecesDirty dirty ps) = None ->
  PositiveMap.find k dirty = None /\
  forall p, In p ps -> slot (leaf (region p)) <> InstanceSlot (symbolOfKey k).
Proof.
  revert dirty. induction ps as [|p rest IH]; intros dirty H; cbn in H.
  - auto.
  - destruct (IH _ H) as [H1 H2].
    destruct (slot (leaf (region p))) as [s|s] eqn:SL.
    + destruct (Pos.eq_dec (symbolKey s) k) as [Eq|Ne].
      * rewrite Eq, PositiveMap.gss in H1. discriminate.
      * rewrite PositiveMap.gso in H1 by congruence.
        split; [exact H1|]. intros q [<-|Iq]; [rewrite SL; intro E; injection E as E'; apply Ne; rewrite E'; apply symbolOfKey_inverse | exact (H2 q Iq)].
    + split; [exact H1|]. intros q [<-|Iq]; [rewrite SL; discriminate | exact (H2 q Iq)].
Qed.

Lemma indexedDeposit_preserves_masks ix e ws e' k :
  indexedDeposit ix e ws = Done e' ->
  (forall p, In p ws -> slot (leaf (region p)) <> InstanceSlot (symbolOfKey k)) ->
  PositiveMap.find k (partialMasks e') = PositiveMap.find k (partialMasks e).
Proof.
  revert e. induction ws as [|w rest IH]; intros e H Hne; cbn in H.
  - injection H as <-. reflexivity.
  - destruct (indexedDepositOne ix e w) as [mid| | | |] eqn:D1; cbn [next] in H; try discriminate.
    rewrite (IH mid H (fun p Ip => Hne p (or_intror Ip))).
    assert (Hslot : slot (leaf (region w)) <> InstanceSlot (symbolOfKey k))
      by (apply Hne; now left).
    assert (Hkey : forall s, slot (leaf (region w)) = InstanceSlot s -> symbolKey s <> k).
    { intros s Hs Eq. apply Hslot. rewrite Hs. f_equal.
      apply symbolKey_inj. rewrite Eq, symbolOfKey_inverse. reflexivity. }
    unfold indexedDepositOne in D1.
    destruct (indexedAllocateSlot ix e (slot (leaf (region w)))) as [st| | | |] eqn:A;
      cbn [next] in D1; try discriminate.
    destruct (fetch (lookup (partialData st) (slot (leaf (region w))))) as [old| | | |];
      cbn [next] in D1; try discriminate.
    destruct (require (pathOffset (positions (leaf (region w))) old)) as [off| | | |];
      cbn [next] in D1; try discriminate.
    destruct (Prepare.depositOne (partialData st) w) as [aft| | | |];
      cbn [next] in D1; try discriminate.
    destruct (fetch (lookup aft (slot (leaf (region w))))) as [v| | | |];
      cbn [next] in D1; try discriminate.
    injection D1 as <-.
    assert (Hmid : forall vv mm,
      PositiveMap.find k (partialMasks (bindPartial st (slot (leaf (region w))) vv mm)) =
      PositiveMap.find k (partialMasks st)).
    { intros vv mm. destruct (slot (leaf (region w))) as [s|s] eqn:SL; [|reflexivity].
      cbn [bindPartial partialMasks]. apply PositiveMap.gso. exact (not_eq_sym (Hkey s eq_refl)). }
    rewrite Hmid. unfold indexedAllocateSlot in A.
    destruct (lookup (partialData e) (slot (leaf (region w)))); [injection A as <-; reflexivity|].
    destruct (require (ixStorage ix _)) as [sd| | | |]; cbn [next] in A; try discriminate.
    destruct (require (ixShape ix _)); cbn [next] in A; try discriminate.
    injection A as <-.
    destruct (slot (leaf (region w))) as [s|s] eqn:SL; [|reflexivity].
    cbn [bindPartial partialMasks]. apply PositiveMap.gso. exact (not_eq_sym (Hkey s eq_refl)).
Qed.

Lemma indexedStoreAndMark_preserves ix e dirty a v e' dirty' k :
  indexedStoreAndMark ix e dirty a v = Done (e', dirty') ->
  PositiveMap.find k dirty' = None ->
  PositiveMap.find k dirty = None /\
  PositiveMap.find k (partialMasks e') = PositiveMap.find k (partialMasks e).
Proof.
  destruct a; cbn [indexedStoreAndMark]; intros H Hk.
  - destruct (checked l v) as [x| | | |]; cbn [next] in H; try discriminate.
    injection H as <- <-.
    destruct s as [s|s].
    + destruct (Pos.eq_dec (symbolKey s) k) as [Eq|Ne].
      * rewrite Eq, PositiveMap.gss in Hk. discriminate.
      * rewrite PositiveMap.gso in Hk by congruence.
        split; [exact Hk|]. cbn [bindFull bindPartial partialMasks].
        apply PositiveMap.gso. exact (not_eq_sym Ne).
    + auto.
  - destruct (prepare (Within l a r) v) as [ws| | | |]; cbn [next] in H; try discriminate.
    destruct (indexedDeposit ix e ws) as [aft| | | |] eqn:D; cbn [next] in H; try discriminate.
    injection H as <- <-.
    destruct (markPiecesDirty_preserves dirty ws k Hk) as [Hd Hne].
    split; [exact Hd | exact (indexedDeposit_preserves_masks ix e ws aft k D Hne)].
  - destruct (prepare (Joined l a) v) as [ws| | | |]; cbn [next] in H; try discriminate.
    destruct (indexedDeposit ix e ws) as [aft| | | |] eqn:D; cbn [next] in H; try discriminate.
    injection H as <- <-.
    destruct (markPiecesDirty_preserves dirty ws k Hk) as [Hd Hne].
    split; [exact Hd | exact (indexedDeposit_preserves_masks ix e ws aft k D Hne)].
Qed.

Definition indexedApplyWriteHardRank ix cache snap w : nat :=
  match envCacheLookup cache snap (write_path w) with
  | Done e => CombSettling.hardRank (indexedStore ix e (write_address w) (write_value w))
  | r => CombSettling.hardRank r
  end.

Lemma indexedApplyWriteHardRank_eq ix cache snap w :
  EnvCacheValid snap cache ->
  indexedApplyWriteHardRank ix cache snap w =
  CombSettling.hardRank (indexedApplyWrite ix snap w).
Proof.
  intro Hv. unfold indexedApplyWriteHardRank, indexedApplyWrite.
  rewrite (envCacheLookup_eq cache snap (write_path w) Hv).
  destruct (partialNode (write_path w) snap) as [e| | | |] eqn:Pn; cbn [next]; try reflexivity.
  destruct (indexedStore ix e (write_address w) (write_value w)) as [after| | | |];
    cbn [next]; try reflexivity.
  unfold savePartialNode.
  assert (Hupd : exists data, updateAt (write_path w) (fun n => Done (save n (partialData after))) (treeData snap) = Done data).
  { unfold partialNode in Pn.
    destruct (descend (write_path w) (treeData snap)) as [node|] eqn:D; [|discriminate].
    assert (Hgen : forall p t, descend p t = Some node ->
      exists data, updateAt p (fun n => Done (save n (partialData after))) t = Done data).
    { intro p. induction p as [|i rest IH]; intros t Dt; cbn in Dt |- *.
      - eexists; reflexivity.
      - destruct (HMap.child t i) as [sub|] eqn:C; [|discriminate].
        cbn [require next]. destruct (IH sub Dt) as [data Hd].
        rewrite Hd. eexists; reflexivity. }
    exact (Hgen (write_path w) (treeData snap) D). }
  destruct Hupd as [data Hd]. rewrite Hd. reflexivity.
Qed.

Fixpoint hardErrorsFastGo ix cache snap (acc : nat) (ws : CombEffect) : nat :=
  match ws with
  | [] => acc
  | w :: rest =>
      let r := Nat.max acc (indexedApplyWriteHardRank ix cache snap w) in
      match r with
      | 3 => 3
      | _ => hardErrorsFastGo ix cache snap r rest
      end
  end.

Lemma hardErrorsFastGo_eq ix cache snap acc ws :
  EnvCacheValid snap cache ->
  hardErrorsFastGo ix cache snap acc ws =
  Nat.max acc (CombSettling.hardErrors (map (indexedApplyWrite ix snap) ws)).
Proof.
  intro Hv. revert acc. induction ws as [|w rest IH]; intro acc; cbn.
  - symmetry; apply Nat.max_0_r.
  - rewrite (indexedApplyWriteHardRank_eq ix cache snap w Hv).
    set (r := Nat.max acc (CombSettling.hardRank (indexedApplyWrite ix snap w))).
    assert (Hb : CombSettling.hardErrors (map (indexedApplyWrite ix snap) rest) <= 3)
      by apply CombSettling.hardErrors_bound.
    destruct r as [|[|[|[|k]]]] eqn:Hr.
    + rewrite IH. subst r. lia.
    + rewrite IH. subst r. lia.
    + rewrite IH. subst r. lia.
    + lia.
    + rewrite IH. subst r. lia.
Qed.

Definition hardErrorsFast ix cache snap ws : nat :=
  hardErrorsFastGo ix cache snap 0 ws.

Lemma hardErrorsFast_eq ix cache snap ws :
  EnvCacheValid snap cache ->
  hardErrorsFast ix cache snap ws =
  CombSettling.hardErrors (map (indexedApplyWrite ix snap) ws).
Proof. intro Hv. apply hardErrorsFastGo_eq; exact Hv. Qed.

Lemma savePartialNode_fresh path snap e :
  savePartialNode path snap (freshPartial e) = savePartialNode path snap e.
Proof. reflexivity. Qed.

Definition masksAlignedWithData (snap : PartialHMap) (p : list InstanceId) : bool :=
  match descend p (treeData snap), descend p (treeMasks snap) with
  | Some dnode, Some mnode =>
      let vs := variables dnode in
      forallb (fun kv =>
        match PositiveMap.find (fst kv) vs with
        | Some v => sameMaskShape v (snd kv)
        | None => true
        end) (PositiveMap.elements (variables mnode))
  | _, None => true
  | None, Some _ => false
  end.

Lemma linearValue_clamped_of_sameMaskShape v mv :
  sameMaskShape v mv = true ->
  N.land (linearValue mv) (N.ones (linearWidth v)) = linearValue mv.
Proof.
  intro Hs. pose proof (linearWidth_sameMaskShape v mv Hs) as W.
  apply N.bits_inj. intro i. rewrite N.land_spec.
  destruct (N.lt_ge_cases i (linearWidth v)) as [Lt|Ge].
  - assert (O : N.testbit (N.ones (linearWidth v)) i = true) by (now apply N.ones_spec_iff).
    now rewrite O, Bool.andb_true_r.
  - rewrite linearValue_high_zero by lia. apply Bool.andb_false_l.
Qed.

Lemma linearWidth_buildMaskValue v m :
  linearWidth (buildMaskValue v m) = linearWidth v.
Proof.
  revert v m. fix IH 1. intros [b|xs] m; cbn [buildMaskValue linearWidth]; [reflexivity|].
  revert m. induction xs as [|x xr IHL]; intro m; cbn; [reflexivity|].
  rewrite IH. f_equal. exact (IHL _).
Qed.

Lemma savePartialNode_linearValue_buildMaskValue v m :
  linearValue (buildMaskValue v m) = N.land m (N.ones (linearWidth v)).
Proof.
  revert v m. fix IH 1. intros [b|xs] m;
    cbn [buildMaskValue linearValue linearWidth].
  - cbn [szValue]. rewrite bits.unsigned_of_Z.
    apply N.bits_inj. intro i. rewrite N.land_spec.
    replace (N.testbit (Z.to_N (Z.of_N m mod 2 ^ Z.pos (szWidth b))) i)
      with (Z.testbit (Z.of_N m mod 2 ^ Z.pos (szWidth b)) (Z.of_N i))
      by (rewrite <- Z.testbit_of_N, Z2N.id
            by (apply Z.mod_pos_bound; apply Z.pow_pos_nonneg; lia);
          reflexivity).
    destruct (N.lt_ge_cases i (N.pos (szWidth b))) as [Lt|Ge].
    + rewrite Z.mod_pow2_bits_low by lia.
      rewrite Z.testbit_of_N.
      assert (O : N.testbit (N.ones (N.pos (szWidth b))) i = true) by (now apply N.ones_spec_iff).
      now rewrite O, Bool.andb_true_r.
    + rewrite Z.mod_pow2_bits_high by lia.
      assert (O : N.testbit (N.ones (N.pos (szWidth b))) i = false)
        by (destruct (N.testbit _ _) eqn:E; [apply N.ones_spec_iff in E; lia | reflexivity]).
      now rewrite O, Bool.andb_false_r.
  - revert m. induction xs as [|x xr IHL]; intro m; cbn [fold_right linearWidth linearValue buildMaskValue].
    + rewrite N.ones_0. symmetry. apply N.land_0_r.
    + rewrite IH, IHL, linearWidth_buildMaskValue.
      apply N.bits_inj. intro i. rewrite !N.lor_spec, !N.land_spec.
      destruct (N.lt_ge_cases i (linearWidth x)) as [Lt|Ge].
      * rewrite N.shiftl_spec_low by exact Lt. rewrite Bool.orb_false_r.
        f_equal. apply eq_true_iff_eq. rewrite !N.ones_spec_iff. split; intros; lia.
      * rewrite N.shiftl_spec_high' by exact Ge.
        rewrite N.land_spec, N.shiftr_spec by apply N.le_0_l.
        assert (O1 : N.testbit (N.ones (linearWidth x)) i = false)
          by (destruct (N.testbit _ _) eqn:E; [apply N.ones_spec_iff in E; lia | reflexivity]).
        rewrite O1, Bool.andb_false_r, Bool.orb_false_l.
        replace (i - linearWidth x + linearWidth x)%N with i by lia.
        f_equal. apply eq_true_iff_eq. rewrite !N.ones_spec_iff. split; intros; lia.
Qed.

Lemma find_fold_buildMaskValue vs pm k :
  PositiveMap.find k (PositiveMap.map linearValue
    (PositiveMap.fold (fun j v acc =>
      let m := match PositiveMap.find j pm with Some m => m | None => N.ones (linearWidth v) end in
      PositiveMap.add j (buildMaskValue v m) acc) vs (PositiveMap.empty Value))) =
  match PositiveMap.find k vs with
  | None => None
  | Some v =>
      let m := match PositiveMap.find k pm with Some m => m | None => N.ones (linearWidth v) end in
      Some (N.land m (N.ones (linearWidth v)))
  end.
Proof.
  unfold PositiveMap.map. rewrite PositiveMap.gmapi, PositiveMap.fold_1.
  assert (H : forall (xs : list (positive * Value)) acc,
    NoDup (map fst xs) ->
    (In k (map fst xs) -> PositiveMap.find k acc = None) ->
    PositiveMap.find k (fold_left (fun a (kv : positive * Value) =>
      let m := match PositiveMap.find (fst kv) pm with Some m => m | None => N.ones (linearWidth (snd kv)) end in
      PositiveMap.add (fst kv) (buildMaskValue (snd kv) m) a) xs acc) =
    match find (fun kv => Pos.eqb (fst kv) k) xs with
    | Some (_, v) =>
        let m := match PositiveMap.find k pm with Some m => m | None => N.ones (linearWidth v) end in
        Some (buildMaskValue v m)
    | None => PositiveMap.find k acc
    end).
  { intro xs. induction xs as [|[j v] rest IH]; intros acc ND Hacc;
      cbn [fold_left find fst snd]; [reflexivity|].
    inversion ND as [|? ? NotIn ND']; subst.
    destruct (Pos.eqb j k) eqn:Eq.
    - apply Pos.eqb_eq in Eq. subst j.
      assert (NoneR : find (fun kv => Pos.eqb (fst kv) k) rest = None).
      { destruct (find _ rest) as [[j' v']|] eqn:F; [|reflexivity].
        apply find_some in F as [InF EqF]. apply Pos.eqb_eq in EqF. cbn in EqF. subst j'.
        exfalso. apply NotIn. apply in_map_iff. exists (k, v'). auto. }
      rewrite IH by (exact ND' || (intro; exfalso; contradiction)).
      rewrite NoneR. apply PositiveMap.gss.
    - assert (Ne : j <> k) by (intro E; subst; rewrite Pos.eqb_refl in Eq; discriminate).
      rewrite IH by (exact ND' || (intro InR; rewrite PositiveMap.gso by congruence; apply Hacc; now right)).
      destruct (find _ rest) as [[j' v']|]; [reflexivity|].
      apply PositiveMap.gso; congruence. }
  assert (ND : NoDup (map fst (PositiveMap.elements vs))).
  { pose proof (PositiveMap.elements_3w vs) as NW.
    induction NW; [constructor|].
    constructor; [|exact IHNW].
    intro InM. apply in_map_iff in InM as [[j w] [E InE]]. cbn in E. subst j.
    apply H0. apply SetoidList.InA_alt. exists (fst x, w). split; [reflexivity | exact InE]. }
  rewrite H by (exact ND || (intro; apply PositiveMap.gempty)).
  destruct (find (fun kv => Pos.eqb (fst kv) k) (PositiveMap.elements vs)) as [[j v]|] eqn:F.
  - apply find_some in F as [InF EqF]. apply Pos.eqb_eq in EqF. cbn in EqF. subst j.
    rewrite (PositiveMap.elements_complete vs k v InF). cbn [option_map].
    f_equal. apply savePartialNode_linearValue_buildMaskValue.
  - destruct (PositiveMap.find k vs) as [v|] eqn:FV; [|rewrite PositiveMap.gempty; reflexivity].
    apply PositiveMap.elements_correct in FV.
    pose proof (find_none _ _ F (k, v) FV) as NE. cbn in NE.
    rewrite Pos.eqb_refl in NE. discriminate.
Qed.

Local Lemma child_install_eq m i t :
  HMap.child (install m i t) i = Some t.
Proof. destruct m; unfold HMap.child, install; apply PositiveMap.gss. Qed.

Lemma descend_saveMasks path data masks e :
  descend path data <> None ->
  let fix saveMasks p d m :=
    match p with
    | [] => Node (PositiveMap.fold (fun k v acc =>
          let mk := match PositiveMap.find k (partialMasks e) with
            | Some mk => mk | None => N.ones (linearWidth v) end in
          PositiveMap.add k (buildMaskValue v mk) acc)
        (own (partialData e)) (PositiveMap.empty Value))
        (let 'Node _ cs := m in cs)
    | i :: rest => match HMap.child d i with
      | None => m
      | Some sub => let old := match HMap.child m i with
          | Some t => t | None => emptyTree end in
        install m i (saveMasks rest sub old) end
    end in
  exists cs, descend path (saveMasks path data masks) =
    Some (Node (PositiveMap.fold (fun k v acc =>
      let mk := match PositiveMap.find k (partialMasks e) with
        | Some mk => mk | None => N.ones (linearWidth v) end in
      PositiveMap.add k (buildMaskValue v mk) acc)
      (own (partialData e)) (PositiveMap.empty Value)) cs).
Proof.
  revert data masks. induction path as [|i rest IH]; intros data masks Hne; cbn in Hne |- *.
  - destruct masks; eexists; reflexivity.
  - destruct (HMap.child data i) as [sub|]; [|contradiction].
    rewrite child_install_eq. apply IH. exact Hne.
Qed.

Lemma descend_updateAt_save path t t' d :
  updateAt path (fun n => Done (save n d)) t = Done t' ->
  descend path t' = Some (save emptyTree d) \/
  exists cs, descend path t' = Some (Node (own d) cs).
Proof.
  revert t t'. induction path as [|i rest IH]; intros t t' H; cbn in H |- *.
  - injection H as <-. right. destruct t; cbn [save]; eexists; reflexivity.
  - destruct (HMap.child t i) as [sub|]; [|discriminate].
    cbn [require next] in H.
    destruct (updateAt rest _ sub) as [aft| | | |] eqn:Ur; cbn [next] in H; try discriminate.
    injection H as <-. rewrite child_install_eq. exact (IH sub aft Ur).
Qed.

Lemma savePartialNode_same_as_ref path snap eFast eRef :
  own (partialData eFast) = own (partialData eRef) ->
  (forall k v, PositiveMap.find k (own (partialData eFast)) = Some v ->
    maskAt eFast (InstanceSlot (symbolOfKey k)) =
    maskAt eRef (InstanceSlot (symbolOfKey k))) ->
  savePartialNode path snap eFast = savePartialNode path snap eRef.
Proof.
  intros Ho Hm. unfold savePartialNode.
  assert (Hupd : updateAt path (fun n => Done (save n (partialData eFast))) (treeData snap) =
                 updateAt path (fun n => Done (save n (partialData eRef))) (treeData snap)).
  { generalize (treeData snap). induction path as [|i rest IH]; intro t; cbn.
    - destruct t; cbn [save]; rewrite Ho; reflexivity.
    - destruct (HMap.child t i); [cbn [require next]; rewrite IH; reflexivity | reflexivity]. }
  rewrite Hupd.
  destruct (updateAt path (fun n => Done (save n (partialData eRef))) (treeData snap))
    as [data| | | |]; cbn [next]; try reflexivity.
  assert (Hfold :
    PositiveMap.fold (fun k v acc =>
      let m := match PositiveMap.find k (partialMasks eFast) with
        | Some m => m | None => N.ones (linearWidth v) end in
      PositiveMap.add k (buildMaskValue v m) acc)
      (own (partialData eFast)) (PositiveMap.empty Value) =
    PositiveMap.fold (fun k v acc =>
      let m := match PositiveMap.find k (partialMasks eRef) with
        | Some m => m | None => N.ones (linearWidth v) end in
      PositiveMap.add k (buildMaskValue v m) acc)
      (own (partialData eRef)) (PositiveMap.empty Value)).
  { rewrite !PositiveMap.fold_1. rewrite Ho.
    assert (Hall : forall (xs : list (positive * Value)) acc,
      (forall k v, In (k, v) xs -> PositiveMap.find k (own (partialData eRef)) = Some v) ->
      fold_left (fun a kv => PositiveMap.add (fst kv)
        (buildMaskValue (snd kv) match PositiveMap.find (fst kv) (partialMasks eFast) with
          | Some m => m | None => N.ones (linearWidth (snd kv)) end) a) xs acc =
      fold_left (fun a kv => PositiveMap.add (fst kv)
        (buildMaskValue (snd kv) match PositiveMap.find (fst kv) (partialMasks eRef) with
          | Some m => m | None => N.ones (linearWidth (snd kv)) end) a) xs acc).
    { intro xs. induction xs as [|[k v] rest IH]; intros acc Hin; cbn; [reflexivity|].
      specialize (Hm k v ltac:(rewrite Ho; exact (Hin k v (or_introl eq_refl)))).
      unfold maskAt, maskEntry, lookup in Hm. rewrite symbolOfKey_inverse in Hm.
      cbn in Hm. rewrite Ho, (Hin k v (or_introl eq_refl)) in Hm.
      unfold Masked.Storage.fullMask in Hm. rewrite valueWidth_eq_linearWidth in Hm.
      rewrite Hm. apply IH. intros k' v' I. apply Hin; now right. }
    apply Hall. intros k v I. now apply PositiveMap.elements_complete. }
  do 2 f_equal.
  clear Hupd. generalize (treeMasks snap). revert data. induction path as [|i rest IH]; intros data0 masks; cbn.
  - f_equal. exact Hfold.
  - destruct (HMap.child data0 i); [f_equal; apply IH | reflexivity].
Qed.

Lemma partialNode_savePartialNode_clamped path snap e mid :
  savePartialNode path snap e = Done mid ->
  exists eRef,
    partialNode path mid = Done eRef /\
    own (partialData eRef) = own (partialData e) /\
    locals (partialData eRef) = PositiveMap.empty Value /\
    localMasks eRef = PositiveMap.empty N /\
    (forall k v, PositiveMap.find k (own (partialData e)) = Some v ->
      maskAt eRef (InstanceSlot (symbolOfKey k)) =
      N.land (maskAt e (InstanceSlot (symbolOfKey k))) (N.ones (linearWidth v))).
Proof.
  intro H. unfold savePartialNode in H.
  destruct (updateAt path _ (treeData snap)) as [data| | | |] eqn:U;
    cbn [next] in H; try discriminate.
  injection H as <-.
  assert (Hd : exists cs, descend path data = Some (Node (own (partialData e)) cs)).
  { destruct (descend_updateAt_save path (treeData snap) data (partialData e) U) as [E|E].
    - rewrite E. eexists; reflexivity.
    - exact E. }
  destruct Hd as [cs Ddata].
  assert (Hne : descend path data <> None) by (rewrite Ddata; discriminate).
  destruct (descend_saveMasks path data (treeMasks snap) e Hne) as [mcs Dmask].
  unfold partialNode.
  replace (descend path (treeData _)) with (Some (Node (own (partialData e)) cs)) by (exact (eq_sym Ddata)).
  cbn [require next].
  replace (descend path (treeMasks _)) with (Some (Node (PositiveMap.fold (fun k v acc =>
    let mk := match PositiveMap.find k (partialMasks e) with
      | Some mk => mk | None => N.ones (linearWidth v) end in
    PositiveMap.add k (buildMaskValue v mk) acc)
    (own (partialData e)) (PositiveMap.empty Value)) mcs)) by (exact (eq_sym Dmask)).
  cbn [variables].
  eexists. split; [reflexivity|].
  repeat split; try reflexivity.
  intros k v Fv. unfold maskAt, maskEntry, lookup. rewrite symbolOfKey_inverse. cbn.
  rewrite Fv, find_fold_buildMaskValue, Fv. reflexivity.
Qed.

Definition BatchInvariant (snap0 : PartialHMap) (p : list InstanceId)
    (eFast : PartialEnv) (dirty : PositiveMap.t unit) (snapRef : PartialHMap) : Prop :=
  exists eRef,
    partialNode p snapRef = Done eRef /\
    own (partialData eFast) = own (partialData eRef) /\
    locals (partialData eFast) = PositiveMap.empty Value /\
    locals (partialData eRef) = PositiveMap.empty Value /\
    localMasks eFast = PositiveMap.empty N /\
    localMasks eRef = PositiveMap.empty N /\
    (forall k v, PositiveMap.find k (own (partialData eFast)) = Some v ->
      maskAt eFast (InstanceSlot (symbolOfKey k)) =
      maskAt eRef (InstanceSlot (symbolOfKey k))) /\
    (forall k v, PositiveMap.find k (own (partialData eFast)) = Some v ->
      N.land (maskAt eFast (InstanceSlot (symbolOfKey k))) (N.ones (linearWidth v)) =
      maskAt eFast (InstanceSlot (symbolOfKey k))) /\
    (match descend p (treeMasks snap0) with
     | None => True
     | Some node => EnvMatchesMasks (variables node) dirty eFast
     end).

(* R2 fast path: batch maximal contiguous RootAt runs at the same path and flush
   via savePartialNodeFast (only calling buildMaskValue on written keys). *)

Lemma partialNode_savePartialNode_full path snap e mid :
  (forall k v, PositiveMap.find k (own (partialData e)) = Some v ->
    N.land (maskAt e (InstanceSlot (symbolOfKey k))) (N.ones (linearWidth v)) =
    maskAt e (InstanceSlot (symbolOfKey k))) ->
  savePartialNode path snap e = Done mid ->
  partialNode path mid = Done (freshPartial e) \/
  (exists eRef,
    partialNode path mid = Done eRef /\
    own (partialData eRef) = own (partialData e) /\
    locals (partialData eRef) = PositiveMap.empty Value /\
    localMasks eRef = PositiveMap.empty N /\
    (forall k v, PositiveMap.find k (own (partialData e)) = Some v ->
      maskAt eRef (InstanceSlot (symbolOfKey k)) =
      maskAt e (InstanceSlot (symbolOfKey k)))).
Proof.
  intros Hcl Hs.
  destruct (partialNode_savePartialNode_clamped path snap e mid Hs)
    as [eRef [Pn [Ho [Hl [Hlm Hm]]]]].
  right. exists eRef. repeat split; auto.
  intros k v Fv. rewrite (Hm k v Fv). exact (Hcl k v Fv).
Qed.

Lemma bindFull_preserves_batch ix snap0 curPath eFast dirty snapRef w l s x :
  BatchInvariant snap0 curPath eFast dirty snapRef ->
  write_path w = curPath ->
  write_address w = RootAt l (InstanceSlot s) ->
  checked l (write_value w) = Done x ->
  let dirty' := PositiveMap.add (symbolKey s) tt dirty in
  exists snapRef',
    indexedApplyWrite ix snapRef w = Done snapRef' /\
    BatchInvariant snap0 curPath (freshPartial (bindFull eFast (InstanceSlot s) x)) dirty' snapRef'.
Proof.
  intros [eRef [Pn [Ho [Hl1 [Hl2 [Hlm1 [Hlm2 [Hmk [Hcl Hmatch]]]]]]]]] Hp Ha Hchk dirty'.
  unfold indexedApplyWrite. rewrite Hp, Pn. cbn [next].
  rewrite Ha. cbn [indexedStore]. rewrite Hchk. cbn [next].
  assert (Hsave : savePartialNode curPath snapRef (bindFull eFast (InstanceSlot s) x) =
                  savePartialNode curPath snapRef (bindFull eRef (InstanceSlot s) x)).
  { apply savePartialNode_same_as_ref.
    - cbn [bindFull bindPartial bind own partialData]. congruence.
    - intros j v Fv. unfold maskAt, maskEntry, lookup.
      rewrite symbolOfKey_inverse. cbn.
      destruct (Pos.eq_dec (symbolKey s) j) as [Eq|Ne].
      + rewrite Eq, !PositiveMap.gss. reflexivity.
      + rewrite !PositiveMap.gso by congruence.
        cbn [bindFull bindPartial bind own partialData] in Fv.
        rewrite PositiveMap.gso in Fv by congruence.
        specialize (Hmk j v Fv). unfold maskAt, maskEntry, lookup in Hmk.
        rewrite symbolOfKey_inverse in Hmk. cbn in Hmk. rewrite Fv in Hmk |- *. exact Hmk. }
  assert (Hupd : exists mid, savePartialNode curPath snapRef (bindFull eRef (InstanceSlot s) x) = Done mid).
  { unfold partialNode in Pn.
    destruct (descend curPath (treeData snapRef)) as [node|] eqn:D; [|discriminate].
    unfold savePartialNode.
    assert (Ex : exists data, updateAt curPath (fun n => Done (save n (partialData (bindFull eRef (InstanceSlot s) x)))) (treeData snapRef) = Done data).
    { assert (Hgen : forall p t, descend p t = Some node ->
        exists data, updateAt p (fun n => Done (save n (partialData (bindFull eRef (InstanceSlot s) x)))) t = Done data).
      { intro p. induction p as [|i rest IH]; intros t Dt; cbn [descend updateAt] in Dt |- *.
        - eexists; reflexivity.
        - destruct (HMap.child t i) as [sub|]; [|discriminate].
          cbn [require next]. destruct (IH sub Dt) as [data Hd]. rewrite Hd. eexists; reflexivity. }
      exact (Hgen curPath (treeData snapRef) D). }
    destruct Ex as [data Hd]. rewrite Hd. eexists; reflexivity. }
  destruct Hupd as [snapRef' Href'].
  exists snapRef'. split; [exact Href'|].
  assert (Hcl' : forall j v, PositiveMap.find j (own (partialData (bindFull eRef (InstanceSlot s) x))) = Some v ->
    N.land (maskAt (bindFull eRef (InstanceSlot s) x) (InstanceSlot (symbolOfKey j))) (N.ones (linearWidth v)) =
    maskAt (bindFull eRef (InstanceSlot s) x) (InstanceSlot (symbolOfKey j))).
  { intros j v Fv. cbn [bindFull bindPartial bind own partialData] in Fv.
    destruct (Pos.eq_dec (symbolKey s) j) as [Eq|Ne].
    - rewrite Eq, PositiveMap.gss in Fv. injection Fv as <-.
      unfold maskAt, maskEntry, lookup; rewrite symbolOfKey_inverse; cbn.
      rewrite Eq, PositiveMap.gss, PositiveMap.gss.
      unfold Masked.Storage.fullMask. rewrite valueWidth_eq_linearWidth. apply N.land_diag.
    - rewrite PositiveMap.gso in Fv by congruence.
      assert (Hfe : PositiveMap.find j (own (partialData eFast)) = Some v) by congruence.
      specialize (Hcl j v Hfe). rewrite (Hmk j v Hfe) in Hcl.
      unfold maskAt, maskEntry, lookup in Hcl |- *.
      rewrite symbolOfKey_inverse in Hcl |- *. cbn in Hcl |- *.
      rewrite PositiveMap.gso by congruence. rewrite PositiveMap.gso by congruence.
      rewrite Ho in Hfe. rewrite Hfe in Hcl |- *. exact Hcl. }
  destruct (partialNode_savePartialNode_clamped curPath snapRef (bindFull eRef (InstanceSlot s) x) snapRef' Href')
    as [eRef' [Pn' [Ho' [Hl' [Hlm' Hm']]]]].
  exists eRef'. repeat split.
  - exact Pn'.
  - rewrite Ho'. cbn. congruence.
  - exact Hl'.
  - exact Hlm'.
  - intros j v Fv.
    assert (Fref : PositiveMap.find j (own (partialData (bindFull eRef (InstanceSlot s) x))) = Some v).
    { cbn in Fv |- *. congruence. }
    rewrite (Hm' j v Fref), (Hcl' j v Fref).
    unfold maskAt, maskEntry, lookup; rewrite symbolOfKey_inverse; cbn.
    destruct (Pos.eq_dec (symbolKey s) j) as [Eq|Ne].
    + rewrite Eq, !PositiveMap.gss. reflexivity.
    + rewrite !PositiveMap.gso by congruence.
      cbn in Fref. rewrite PositiveMap.gso in Fref by congruence.
      assert (Hfe : PositiveMap.find j (own (partialData eFast)) = Some v) by congruence.
      specialize (Hmk j v Hfe). unfold maskAt, maskEntry, lookup in Hmk.
      rewrite symbolOfKey_inverse in Hmk. cbn in Hmk. rewrite Hfe in Hmk |- *.
      exact Hmk.
  - intros j v Fv.
    cbn [freshPartial freshFrame bindFull bindPartial bind own partialData] in Fv.
    destruct (Pos.eq_dec (symbolKey s) j) as [Eq|Ne].
    + rewrite Eq, PositiveMap.gss in Fv. injection Fv as <-.
      unfold maskAt, maskEntry, lookup; rewrite symbolOfKey_inverse; cbn.
      rewrite Eq, !PositiveMap.gss. unfold Masked.Storage.fullMask.
      rewrite valueWidth_eq_linearWidth. apply N.land_diag.
    + rewrite PositiveMap.gso in Fv by congruence.
      specialize (Hcl j v Fv).
      unfold maskAt, maskEntry, lookup in Hcl |- *; rewrite symbolOfKey_inverse in Hcl |- *; cbn in Hcl |- *.
      rewrite PositiveMap.gso by congruence. rewrite PositiveMap.gso by congruence. exact Hcl.
  - destruct (descend curPath (treeMasks snap0)) as [node|]; [|exact I].
    intros j mv Dj Hm0. cbn [freshPartial partialMasks bindFull bindPartial].
    subst dirty'.
    destruct (Pos.eq_dec (symbolKey s) j) as [Eq|Ne].
    + rewrite Eq, PositiveMap.gss in Dj. discriminate.
    + rewrite PositiveMap.gso in Dj by congruence.
      rewrite PositiveMap.gso by congruence. exact (Hmatch j mv Dj Hm0).
Qed.

Lemma masksAlignedWithData_init snap0 p e0 :
  masksAlignedWithData snap0 p = true ->
  partialNode p snap0 = Done e0 ->
  BatchInvariant snap0 p e0 (PositiveMap.empty unit) snap0.
Proof.
  intros Halign Pn. exists e0. repeat split; auto.
  - unfold partialNode in Pn. destruct (descend p (treeData snap0)); cbn in Pn; try discriminate.
    injection Pn as <-. reflexivity.
  - unfold partialNode in Pn. destruct (descend p (treeData snap0)); cbn in Pn; try discriminate.
    injection Pn as <-. reflexivity.
  - unfold partialNode in Pn. destruct (descend p (treeData snap0)); cbn in Pn; try discriminate.
    injection Pn as <-. reflexivity.
  - unfold partialNode in Pn. destruct (descend p (treeData snap0)); cbn in Pn; try discriminate.
    injection Pn as <-. reflexivity.
  - intros k v Fv. unfold partialNode in Pn.
    destruct (descend p (treeData snap0)) as [dnode|] eqn:Dd; cbn in Pn; try discriminate.
    injection Pn as <-. cbn [own partialData enter] in Fv.
    unfold maskAt, maskEntry, lookup; rewrite symbolOfKey_inverse; cbn.
    rewrite Fv. unfold PositiveMap.map. rewrite PositiveMap.gmapi.
    unfold masksAlignedWithData in Halign. rewrite Dd in Halign.
    destruct (descend p (treeMasks snap0)) as [mnode|] eqn:Dm.
    + destruct (PositiveMap.find k (variables mnode)) as [mv|] eqn:Fm; cbn [option_map].
      * rewrite forallb_forall in Halign.
        specialize (Halign (k, mv) (PositiveMap.elements_correct _ _ Fm)). cbn in Halign.
        rewrite Fv in Halign. exact (linearValue_clamped_of_sameMaskShape v mv Halign).
      * unfold Masked.Storage.fullMask. rewrite valueWidth_eq_linearWidth. apply N.land_diag.
    + cbn [option_map]. unfold Masked.Storage.fullMask. rewrite valueWidth_eq_linearWidth.
      rewrite PositiveMap.gempty. apply N.land_diag.
  - unfold partialNode in Pn. destruct (descend p (treeData snap0)); cbn in Pn; try discriminate.
    injection Pn as <-.
    destruct (descend p (treeMasks snap0)) as [mnode|]; [|exact I].
    intros k mv _ Fm. cbn [partialMasks]. unfold PositiveMap.map. rewrite PositiveMap.gmapi, Fm.
    reflexivity.
Qed.

(* Zero-fuel structural Fixpoint: flush returns remaining list! *)
Fixpoint runRootRun (ix : DesignIndex) (curPath : list InstanceId) (eFast : PartialEnv)
    (dirty : PositiveMap.t unit) (ws : CombEffect)
    : Result (PartialEnv * PositiveMap.t unit * CombEffect) :=
  match ws with
  | [] => Done (eFast, dirty, [])
  | w :: rest =>
      if list_eq_dec instance_id_eq_dec (write_path w) curPath then
        match write_address w with
        | RootAt l (InstanceSlot s) =>
            take x <- checked l (write_value w);
            let dirty' := PositiveMap.add (symbolKey s) tt dirty in
            runRootRun ix curPath (freshPartial (bindFull eFast (InstanceSlot s) x)) dirty' rest
        | _ => Done (eFast, dirty, w :: rest)
        end
      else Done (eFast, dirty, w :: rest)
  end.

Lemma savePartialNode_done_of_partialNode path snap e :
  partialNode path snap = Done e ->
  forall e', exists mid, savePartialNode path snap e' = Done mid.
Proof.
  intro Pn. unfold partialNode in Pn.
  destruct (descend path (treeData snap)) as [node|] eqn:D; [|discriminate].
  intro e'. unfold savePartialNode.
  assert (Ex : exists d, updateAt path (fun n => Done (save n (partialData e'))) (treeData snap) = Done d).
  { assert (Hgen : forall p t, descend p t = Some node ->
      exists d, updateAt p (fun n => Done (save n (partialData e'))) t = Done d).
    { intro p. induction p as [|i rest IH]; intros t Dt; cbn in Dt |- *.
      - eexists; reflexivity.
      - destruct (HMap.child t i) as [sub|]; [|discriminate].
        cbn [require next]. destruct (IH sub Dt) as [d Hd]. rewrite Hd. eexists; reflexivity. }
    exact (Hgen path (treeData snap) D). }
  destruct Ex as [d Hd]. rewrite Hd. eexists; reflexivity.
Qed.

(* Note: install_install overwrites the exact tree entry! Let's prove it once cleanly. *)
Lemma pmap_add_same {A} (m : PositiveMap.tree A) k v1 v2 :
  PositiveMap.add k v2 (PositiveMap.add k v1 m) = PositiveMap.add k v2 m.
Proof.
  assert (Hleaf : forall k0,
    PositiveMap.add k0 v2 (PositiveMap.add k0 v1 (PositiveMap.Leaf A)) =
    PositiveMap.add k0 v2 (PositiveMap.Leaf A)).
  { intro k0. induction k0; cbn; f_equal; auto. }
  revert k. induction m as [|l IHl v r IHr]; intro k;
    [apply Hleaf | destruct k; cbn; f_equal; auto].
Qed.

Lemma install_overwrite m i t1 t2 :
  install (install m i t1) i t2 = install m i t2.
Proof. destruct m; unfold install; f_equal; apply pmap_add_same. Qed.

Lemma savePartialNode_idem path snap e1 mid e2 :
  savePartialNode path snap e1 = Done mid ->
  savePartialNode path mid e2 = savePartialNode path snap e2.
Proof.
  intro H. unfold savePartialNode in *.
  destruct (updateAt path (fun n => Done (save n (partialData e1))) (treeData snap)) as [d1| | | |] eqn:U1;
    cbn [next] in H; try discriminate.
  injection H as <-.
  assert (Hupd : forall p t t1,
    updateAt p (fun n => Done (save n (partialData e1))) t = Done t1 ->
    updateAt p (fun n => Done (save n (partialData e2))) t1 =
    updateAt p (fun n => Done (save n (partialData e2))) t).
  { intro p. induction p as [|i rest IH]; intros t t1 Hu; cbn in Hu |- *.
    - injection Hu as <-. destruct t; reflexivity.
    - destruct (HMap.child t i) as [sub|]; [|discriminate].
      cbn [require next] in Hu.
      destruct (updateAt rest _ sub) as [aft| | | |] eqn:Ur; cbn [next] in Hu; try discriminate.
      injection Hu as <-. rewrite child_install_eq.
      cbn [require next]. rewrite (IH sub aft Ur).
      destruct (updateAt rest (fun n => Done (save n (partialData e2))) sub); cbn [next]; try reflexivity.
      f_equal. apply install_overwrite. }
  cbn [treeData treeMasks].
  rewrite (Hupd path (treeData snap) d1 U1).
  destruct (updateAt path (fun n => Done (save n (partialData e2))) (treeData snap)) as [d2| | | |] eqn:U2; cbn [next]; try reflexivity.
  do 2 f_equal.
  assert (Hshape : forall p t t1 t2,
    updateAt p (fun n => Done (save n (partialData e1))) t = Done t1 ->
    updateAt p (fun n => Done (save n (partialData e2))) t = Done t2 ->
    forall m1,
      (fix saveMasks p0 d0 m0 :=
        match p0 with
        | [] => Node (PositiveMap.fold (fun k v acc =>
              let mk := match PositiveMap.find k (partialMasks e2) with
                | Some mk => mk | None => N.ones (linearWidth v) end in
              PositiveMap.add k (buildMaskValue v mk) acc)
            (own (partialData e2)) (PositiveMap.empty Value))
            (let 'Node _ cs := m0 in cs)
        | i :: rest => match HMap.child d0 i with
          | None => m0
          | Some sub => let old := match HMap.child m0 i with
              | Some t => t | None => emptyTree end in
            install m0 i (saveMasks rest sub old) end
        end) p t2
      ((fix saveMasks p0 d0 m0 :=
        match p0 with
        | [] => Node (PositiveMap.fold (fun k v acc =>
              let mk := match PositiveMap.find k (partialMasks e1) with
                | Some mk => mk | None => N.ones (linearWidth v) end in
              PositiveMap.add k (buildMaskValue v mk) acc)
            (own (partialData e1)) (PositiveMap.empty Value))
            (let 'Node _ cs := m0 in cs)
        | i :: rest => match HMap.child d0 i with
          | None => m0
          | Some sub => let old := match HMap.child m0 i with
              | Some t => t | None => emptyTree end in
            install m0 i (saveMasks rest sub old) end
        end) p t1 m1) =
      (fix saveMasks p0 d0 m0 :=
        match p0 with
        | [] => Node (PositiveMap.fold (fun k v acc =>
              let mk := match PositiveMap.find k (partialMasks e2) with
                | Some mk => mk | None => N.ones (linearWidth v) end in
              PositiveMap.add k (buildMaskValue v mk) acc)
            (own (partialData e2)) (PositiveMap.empty Value))
            (let 'Node _ cs := m0 in cs)
        | i :: rest => match HMap.child d0 i with
          | None => m0
          | Some sub => let old := match HMap.child m0 i with
              | Some t => t | None => emptyTree end in
            install m0 i (saveMasks rest sub old) end
        end) p t2 m1).
  { intro p. induction p as [|i rest IH]; intros t t1 t2 Hu1 Hu2 m1; cbn in Hu1, Hu2 |- *.
    - destruct m1; reflexivity.
    - destruct (HMap.child t i) as [s|]; [|discriminate].
      cbn [require next] in Hu1, Hu2.
      destruct (updateAt rest (fun n => Done (save n (partialData e1))) s) as [s1| | | |] eqn:Ur1; cbn [next] in Hu1; try discriminate.
      destruct (updateAt rest (fun n => Done (save n (partialData e2))) s) as [s2| | | |] eqn:Ur2; cbn [next] in Hu2; try discriminate.
      injection Hu1 as <-. injection Hu2 as <-.
      rewrite !child_install_eq.
      rewrite (IH s s1 s2 Ur1 Ur2).
      apply install_overwrite. }
  exact (Hshape path (treeData snap) d1 d2 U1 U2 (treeMasks snap)).
Qed.

Definition BatchInvariantPost (snap0 : PartialHMap) (curPath : list InstanceId)
    (eFast : PartialEnv) (dirty : PositiveMap.t unit) (snapRef : PartialHMap) : Prop :=
  BatchInvariant snap0 curPath eFast dirty snapRef /\
  (forall f, savePartialNode curPath snapRef f = savePartialNode curPath snap0 f) /\
  (exists eRef, partialNode curPath snapRef = Done eRef /\
    savePartialNode curPath snapRef eRef = Done snapRef).

Lemma runRootRun_post_spec snap0 curPath eFast dirty ws snapRef ix :
  BatchInvariantPost snap0 curPath eFast dirty snapRef ->
  match runRootRun ix curPath eFast dirty ws with
  | Done (eEnd, dirtyEnd, rem) =>
      List.length rem <= List.length ws /\
      exists mid,
        savePartialNodeFast curPath snap0 dirtyEnd eEnd = Done mid /\
        indexedApplyEffect ix snapRef ws = indexedApplyEffect ix mid rem
  | r =>
      indexedApplyEffect ix snapRef ws =
      match r with
      | Missing => Missing | Invalid => Invalid | Unsafe => Unsafe | Exhausted => Exhausted
      | Done _ => Invalid
      end
  end.
Proof.
  revert eFast dirty snapRef. induction ws as [|w rest IH]; intros eFast dirty snapRef Hpost;
    cbn [runRootRun].
  - destruct Hpost as [Hinv [Hsame [eRef0 [Pn0 Hsave0]]]].
    destruct Hinv as [eRef [Pn [Ho [_ [_ [_ [_ [Hmk [_ Hmatch]]]]]]]]].
    assert (eRef = eRef0) by congruence. subst eRef0.
    split; [lia|].
    exists snapRef. split.
    + rewrite (savePartialNodeFast_eq curPath snap0 dirty eFast Hmatch).
      rewrite (savePartialNode_same_as_ref curPath snap0 eFast eRef Ho Hmk).
      rewrite <- Hsame. exact Hsave0.
    + reflexivity.
  - destruct (list_eq_dec instance_id_eq_dec (write_path w) curPath) as [Hp|Np].
    + destruct (write_address w) as [l [s|s] | l a r | l aa] eqn:Ha.
      * destruct (checked l (write_value w)) as [x| | | |] eqn:Hchk; cbn [next].
        -- set (dirty' := PositiveMap.add (symbolKey s) tt dirty).
           destruct Hpost as [Hinv [Hsame _]].
           destruct (bindFull_preserves_batch ix snap0 curPath eFast dirty snapRef w l s x Hinv Hp Ha Hchk)
             as [snapRef' [Hw Hinv']].
           assert (Hsame' : forall f, savePartialNode curPath snapRef' f = savePartialNode curPath snap0 f).
           { intro f. unfold indexedApplyWrite in Hw.
             destruct (partialNode (write_path w) snapRef); cbn in Hw; try discriminate.
             destruct (indexedStore ix _ _ _); cbn in Hw; try discriminate.
             rewrite (savePartialNode_idem curPath snapRef _ snapRef' f ltac:(rewrite <- Hp; exact Hw)).
             exact (Hsame f). }
           assert (Hpost' : BatchInvariantPost snap0 curPath (freshPartial (bindFull eFast (InstanceSlot s) x)) dirty' snapRef').
           { split; [exact Hinv' | split; [exact Hsame'|]].
             destruct Hinv' as [eRef' [Pn' [Ho' [_ [_ [_ [_ [Hmk' [Hcl' _]]]]]]]]].
             exists eRef'. split; [exact Pn'|].
             unfold indexedApplyWrite in Hw. rewrite Hp in Hw.
             destruct (partialNode curPath snapRef) as [er| | | |] eqn:Pn_er; cbn in Hw; try discriminate.
             rewrite Ha in Hw. cbn [indexedStore] in Hw. rewrite Hchk in Hw. cbn [next] in Hw.
             rewrite (savePartialNode_idem curPath snapRef _ snapRef' eRef' Hw).
             assert (Heq : savePartialNode curPath snapRef eRef' =
               savePartialNode curPath snapRef (bindFull er (InstanceSlot s) x)).
             { apply savePartialNode_same_as_ref.
               - rewrite <- Ho'. destruct Hinv as [er0 [Pnr [Hor _]]].
                 replace er with er0 by congruence. cbn [freshPartial freshFrame bindFull bindPartial bind own partialData].
                 rewrite Hor. reflexivity.
               - intros j v Fv.
                 specialize (Hmk' j v ltac:(rewrite Ho'; exact Fv)).
                 rewrite <- Hmk'.
                 destruct Hinv as [er0 [Pnr [Hor [_ [_ [_ [_ [Hmkr _]]]]]]]].
                 replace er with er0 by congruence.
                 unfold maskAt, maskEntry, lookup; rewrite symbolOfKey_inverse; cbn.
                 destruct (Pos.eq_dec (symbolKey s) j) as [Eq|Ne].
                 + rewrite Eq, !PositiveMap.gss. reflexivity.
                 + rewrite !PositiveMap.gso by congruence.
                   rewrite <- Ho' in Fv. cbn [freshPartial freshFrame bindFull bindPartial bind own partialData] in Fv.
                   rewrite PositiveMap.gso in Fv by congruence.
                   specialize (Hmkr j v Fv). unfold maskAt, maskEntry, lookup in Hmkr.
                   rewrite symbolOfKey_inverse in Hmkr. cbn in Hmkr. rewrite Fv in Hmkr |- *.
                   exact Hmkr. }
             rewrite Heq. exact Hw. }
           pose proof (IH (freshPartial (bindFull eFast (InstanceSlot s) x)) dirty' snapRef' Hpost') as Hrec.
           cbn [indexedApplyEffect]. rewrite Hw. cbn [next].
           destruct (runRootRun ix curPath (freshPartial (bindFull eFast (InstanceSlot s) x)) dirty' rest)
             as [[[eEnd dirtyEnd] rem]| | | |]; try exact Hrec.
           destruct Hrec as [Hlen Hmid]. split; [cbn; lia | exact Hmid].
        -- destruct Hpost as [[eRef [Pn _]] _].
           cbn [indexedApplyEffect]. unfold indexedApplyWrite. rewrite Hp, Pn, Ha.
           cbn [next indexedStore]. rewrite Hchk. reflexivity.
        -- destruct Hpost as [[eRef [Pn _]] _].
           cbn [indexedApplyEffect]. unfold indexedApplyWrite. rewrite Hp, Pn, Ha.
           cbn [next indexedStore]. rewrite Hchk. reflexivity.
        -- destruct Hpost as [[eRef [Pn _]] _].
           cbn [indexedApplyEffect]. unfold indexedApplyWrite. rewrite Hp, Pn, Ha.
           cbn [next indexedStore]. rewrite Hchk. reflexivity.
        -- destruct Hpost as [[eRef [Pn _]] _].
           cbn [indexedApplyEffect]. unfold indexedApplyWrite. rewrite Hp, Pn, Ha.
           cbn [next indexedStore]. rewrite Hchk. reflexivity.
      * destruct Hpost as [Hinv [Hsame [eRef0 [Pn0 Hsave0]]]].
        destruct Hinv as [eRef [Pn [Ho [_ [_ [_ [_ [Hmk [_ Hmatch]]]]]]]]].
        assert (eRef = eRef0) by congruence. subst eRef0.
        split; [lia|]. exists snapRef. split.
        -- rewrite (savePartialNodeFast_eq curPath snap0 dirty eFast Hmatch).
           rewrite (savePartialNode_same_as_ref curPath snap0 eFast eRef Ho Hmk).
           rewrite <- Hsame. exact Hsave0.
        -- reflexivity.
      * destruct Hpost as [Hinv [Hsame [eRef0 [Pn0 Hsave0]]]].
        destruct Hinv as [eRef [Pn [Ho [_ [_ [_ [_ [Hmk [_ Hmatch]]]]]]]]].
        assert (eRef = eRef0) by congruence. subst eRef0.
        split; [lia|]. exists snapRef. split.
        -- rewrite (savePartialNodeFast_eq curPath snap0 dirty eFast Hmatch).
           rewrite (savePartialNode_same_as_ref curPath snap0 eFast eRef Ho Hmk).
           rewrite <- Hsame. exact Hsave0.
        -- reflexivity.
      * destruct Hpost as [Hinv [Hsame [eRef0 [Pn0 Hsave0]]]].
        destruct Hinv as [eRef [Pn [Ho [_ [_ [_ [_ [Hmk [_ Hmatch]]]]]]]]].
        assert (eRef = eRef0) by congruence. subst eRef0.
        split; [lia|]. exists snapRef. split.
        -- rewrite (savePartialNodeFast_eq curPath snap0 dirty eFast Hmatch).
           rewrite (savePartialNode_same_as_ref curPath snap0 eFast eRef Ho Hmk).
           rewrite <- Hsame. exact Hsave0.
        -- reflexivity.
    + destruct Hpost as [Hinv [Hsame [eRef0 [Pn0 Hsave0]]]].
      destruct Hinv as [eRef [Pn [Ho [_ [_ [_ [_ [Hmk [_ Hmatch]]]]]]]]].
      assert (eRef = eRef0) by congruence. subst eRef0.
      split; [lia|]. exists snapRef. split.
      * rewrite (savePartialNodeFast_eq curPath snap0 dirty eFast Hmatch).
        rewrite (savePartialNode_same_as_ref curPath snap0 eFast eRef Ho Hmk).
        rewrite <- Hsame. exact Hsave0.
      * reflexivity.
Qed.

Fixpoint indexedApplyEffectBatchedFuel (fuel : nat) ix cache snap ws : Result PartialHMap :=
  match fuel, ws with
  | 0, _ => indexedApplyEffect ix snap ws
  | _, [] => Done snap
  | S n, w :: rest =>
      if masksAlignedWithData snap (write_path w) then
        match write_address w with
        | RootAt l (InstanceSlot s) =>
            take e0 <- envCacheLookup cache snap (write_path w);
            take x <- checked l (write_value w);
            let dirty' := PositiveMap.add (symbolKey s) tt (PositiveMap.empty unit) in
            take rr <- runRootRun ix (write_path w) (freshPartial (bindFull e0 (InstanceSlot s) x)) dirty' rest;
            let '(eEnd, dirtyEnd, rem) := rr in
            take mid <- savePartialNodeFast (write_path w) snap dirtyEnd eEnd;
            indexedApplyEffectBatchedFuel n ix emptyPathNode mid rem
        | _ =>
            take aft <- indexedApplyWrite ix snap w;
            indexedApplyEffectBatchedFuel n ix emptyPathNode aft rest
        end
      else indexedApplyEffect ix snap ws
  end.

Definition indexedApplyEffectBatched ix cache snap ws : Result PartialHMap :=
  indexedApplyEffectBatchedFuel (List.length ws) ix cache snap ws.

Theorem indexedApplyEffectBatched_eq ix cache snap ws :
  EnvCacheValid snap cache ->
  indexedApplyEffectBatched ix cache snap ws = indexedApplyEffect ix snap ws.
Proof.
  intro Hv. unfold indexedApplyEffectBatched.
  assert (H : forall fuel snap0 cache0 ws0,
    EnvCacheValid snap0 cache0 ->
    List.length ws0 <= fuel ->
    indexedApplyEffectBatchedFuel fuel ix cache0 snap0 ws0 =
    indexedApplyEffect ix snap0 ws0).
  { induction fuel as [|n IH]; intros snap0 cache0 ws0 Hv0 Hlen.
    - reflexivity.
    - destruct ws0 as [|w rest]; [reflexivity|].
      cbn [indexedApplyEffectBatchedFuel].
      destruct (masksAlignedWithData snap0 (write_path w)) eqn:Halign; [|reflexivity].
      destruct (write_address w) as [l [s|s] | l a r | l aa] eqn:Ha.
      + rewrite (envCacheLookup_eq cache0 snap0 (write_path w) Hv0).
        cbn [indexedApplyEffect]. unfold indexedApplyWrite.
        destruct (partialNode (write_path w) snap0) as [e0| | | |] eqn:Pn0; cbn [next]; try reflexivity.
        rewrite Ha. cbn [indexedStore].
        destruct (checked l (write_value w)) as [x| | | |] eqn:Hchk; cbn [next]; try reflexivity.
        pose proof (masksAlignedWithData_init snap0 (write_path w) e0 Halign Pn0) as Hinv0.
        set (dirty' := PositiveMap.add (symbolKey s) tt (PositiveMap.empty unit)).
        destruct (bindFull_preserves_batch ix snap0 (write_path w) e0 (PositiveMap.empty unit) snap0 w l s x Hinv0 eq_refl Ha Hchk)
          as [snap1 [Hw1 Hinv1]].
        unfold indexedApplyWrite in Hw1. rewrite Pn0, Ha in Hw1. cbn [next indexedStore] in Hw1.
        rewrite Hchk in Hw1. cbn [next] in Hw1. rewrite Hw1. cbn [next].
        assert (Hpost1 : BatchInvariantPost snap0 (write_path w) (freshPartial (bindFull e0 (InstanceSlot s) x)) dirty' snap1).
        { split; [exact Hinv1|]. split.
          - intro f. exact (savePartialNode_idem (write_path w) snap0 _ snap1 f Hw1).
          - destruct Hinv1 as [eRef1 [Pn1 [Ho1 [_ [_ [_ [_ [Hmk1 _]]]]]]]].
            exists eRef1. split; [exact Pn1|].
            rewrite (savePartialNode_idem (write_path w) snap0 _ snap1 eRef1 Hw1).
            rewrite <- (savePartialNode_same_as_ref (write_path w) snap0 (freshPartial (bindFull e0 (InstanceSlot s) x)) eRef1 Ho1 Hmk1).
            exact Hw1. }
        pose proof (runRootRun_post_spec snap0 (write_path w)
          (freshPartial (bindFull e0 (InstanceSlot s) x)) dirty' rest snap1 ix Hpost1) as Hrr.
        destruct (runRootRun ix (write_path w) (freshPartial (bindFull e0 (InstanceSlot s) x)) dirty' rest)
          as [[[eEnd dirtyEnd] rem]| | | |]; cbn [next];
          try (exact (eq_sym Hrr)).
        destruct Hrr as [Hrem [mid [Hsave Heff]]].
        rewrite Hsave. cbn [next]. rewrite Heff.
        apply IH.
        * intros p0 r0 F. rewrite pathTrieFind_empty in F. discriminate.
        * cbn in Hlen. lia.
      + cbn [indexedApplyEffect].
        destruct (indexedApplyWrite ix snap0 w) as [aft| | | |]; cbn [next]; try reflexivity.
        apply IH.
        * intros p0 r0 F. rewrite pathTrieFind_empty in F. discriminate.
        * cbn in Hlen. lia.
      + cbn [indexedApplyEffect].
        destruct (indexedApplyWrite ix snap0 w) as [aft| | | |]; cbn [next]; try reflexivity.
        apply IH.
        * intros p0 r0 F. rewrite pathTrieFind_empty in F. discriminate.
        * cbn in Hlen. lia.
      + cbn [indexedApplyEffect].
        destruct (indexedApplyWrite ix snap0 w) as [aft| | | |]; cbn [next]; try reflexivity.
        apply IH.
        * intros p0 r0 F. rewrite pathTrieFind_empty in F. discriminate.
        * cbn in Hlen. lia. }
  apply H; [exact Hv | lia].
Qed.

Definition indexedMergeEffectsUnchecked ix snapshot es :=
  let es := canonicalEffects es in
  if disjointEffects es then
    match CombSettling.hardErrors (map (indexedApplyWrite ix snapshot) (concat es)) with
    | 0 => indexedApplyEffect ix snapshot (concat es)
    | rank => CombSettling.raiseHard rank
    end
  else Invalid.

Lemma indexedMergeEffectsUnchecked_eq d snapshot es :
  indexedMergeEffectsUnchecked (indexDesign d) snapshot es =
  mergeEffectsUnchecked d snapshot es.
Proof.
  unfold indexedMergeEffectsUnchecked, mergeEffectsUnchecked.
  destruct (disjointEffects (canonicalEffects es)); [|reflexivity].
  assert (M : map (indexedApplyWrite (indexDesign d) snapshot) (concat (canonicalEffects es)) =
    map (applyWrite d snapshot) (concat (canonicalEffects es))).
  { apply map_ext. apply indexedApplyWrite_eq. }
  rewrite M. destruct (CombSettling.hardErrors _); [apply indexedApplyEffect_eq | reflexivity].
Qed.

Definition partialIdentical (a b : PartialHMap) : bool :=
  snapshotIdentical (treeData a) (treeData b) &&
  snapshotIdentical (treeMasks a) (treeMasks b).

Lemma partialIdentical_spec a b : partialIdentical a b = true <-> a = b.
Proof.
  unfold partialIdentical. rewrite andb_true_iff, !snapshotIdentical_spec.
  destruct a, b; cbn; split; [intros [-> ->]; reflexivity | intro E; injection E as -> ->; auto].
Qed.

Definition indexedMergeEffectsUncheckedFast ix cache snapshot es :=
  let es := canonicalEffects es in
  if indexedDisjointEffects ix es then
    let flat := concat es in
    match hardErrorsFast ix cache snapshot flat with
    | 0 => indexedApplyEffectBatched ix cache snapshot flat
    | rank => CombSettling.raiseHard rank
    end
  else Invalid.

Lemma indexedMergeEffectsUncheckedFast_eq d cache snapshot es :
  EnvCacheValid snapshot cache ->
  indexedMergeEffectsUncheckedFast (indexDesign d) cache snapshot es =
  indexedMergeEffectsUnchecked (indexDesign d) snapshot es.
Proof.
  intro Hv. unfold indexedMergeEffectsUncheckedFast, indexedMergeEffectsUnchecked.
  rewrite indexedDisjointEffects_eq.
  destruct (disjointEffects (canonicalEffects es)); [|reflexivity].
  rewrite (hardErrorsFast_eq (indexDesign d) cache snapshot _ Hv).
  destruct (CombSettling.hardErrors _); [apply indexedApplyEffectBatched_eq; exact Hv | reflexivity].
Qed.

Definition indexedMergeEffects ix snapshot es :=
  take after <- indexedMergeEffectsUnchecked ix snapshot es;
  if indexedInformationCheckAt (treeDepth (treeData snapshot)) [] snapshot after then
    if N.ltb (indexedKnownCountN snapshot) (indexedKnownCountN after) then Done after
    else if indexedInformationCheckAt (treeDepth (treeData after)) [] after snapshot
         then Done snapshot else Invalid
  else Invalid.

Definition indexedMergeEffectsCached ix cache snapshot es : Result PartialHMap :=
  take after <- indexedMergeEffectsUncheckedFast ix cache snapshot es;
  if partialIdentical after snapshot then Done snapshot
  else if infoCheckNode (treeDepth (treeData snapshot))
            (Some (treeData snapshot)) (Some (treeMasks snapshot))
            (Some (treeData after)) (Some (treeMasks after)) then
         if N.ltb (indexedKnownCountN snapshot) (indexedKnownCountN after) then Done after
         else if infoCheckNode (treeDepth (treeData after))
                   (Some (treeData after)) (Some (treeMasks after))
                   (Some (treeData snapshot)) (Some (treeMasks snapshot))
              then Done snapshot else Invalid
       else Invalid.

Definition indexedMergeEffectsWithKnown ix cache (knownSnap : N) snapshot es
    : Result (PartialHMap * N) :=
  take after <- indexedMergeEffectsUncheckedFast ix cache snapshot es;
  if partialIdentical after snapshot then Done (snapshot, knownSnap)
  else if infoCheckNode (treeDepth (treeData snapshot))
            (Some (treeData snapshot)) (Some (treeMasks snapshot))
            (Some (treeData after)) (Some (treeMasks after)) then
         let knownAfter := indexedKnownCountN after in
         if N.ltb knownSnap knownAfter then Done (after, knownAfter)
         else if infoCheckNode (treeDepth (treeData after))
                   (Some (treeData after)) (Some (treeMasks after))
                   (Some (treeData snapshot)) (Some (treeMasks snapshot))
              then Done (snapshot, knownSnap) else Invalid
       else Invalid.

Definition finishEffectsKnown
    (mergeKnown : PartialHMap -> list CombEffect -> Result (PartialHMap * N))
    (snapshot : PartialHMap) (rs : list (Result CombEffect))
    : Result (PartialHMap * N * bool) :=
  let merged := mergeKnown snapshot (CombSettling.effects rs) in
  match Nat.max (CombSettling.hardErrors rs) (CombSettling.hardRank merged) with
  | 0 => take after <- merged; Done (fst after, snd after, CombSettling.pending rs)
  | rank => CombSettling.raiseHard rank
  end.

Lemma indexedMergeEffectsCached_eq d cache snap es :
  EnvCacheValid snap cache ->
  indexedMergeEffectsCached (indexDesign d) cache snap es =
  indexedMergeEffects (indexDesign d) snap es.
Proof.
  intro Hv. unfold indexedMergeEffectsCached, indexedMergeEffects.
  rewrite (indexedMergeEffectsUncheckedFast_eq d cache snap es Hv).
  destruct (indexedMergeEffectsUnchecked (indexDesign d) snap es) as [after| | | |];
    cbn [next]; try reflexivity.
  destruct (partialIdentical after snap) eqn:Pid.
  - apply partialIdentical_spec in Pid. subst after.
    rewrite !indexedInformationCheckAt_eq, informationCheckAt_refl, N.ltb_irrefl.
    reflexivity.
  - reflexivity.
Qed.

Lemma indexedMergeEffectsWithKnown_eq d cache knownSnap snap es :
  EnvCacheValid snap cache ->
  knownSnap = indexedKnownCountN snap ->
  indexedMergeEffectsWithKnown (indexDesign d) cache knownSnap snap es =
  (take after <- indexedMergeEffects (indexDesign d) snap es;
   Done (after, indexedKnownCountN after)).
Proof.
  intros Hv Hk. unfold indexedMergeEffectsWithKnown, indexedMergeEffects.
  rewrite (indexedMergeEffectsUncheckedFast_eq d cache snap es Hv), Hk.
  destruct (indexedMergeEffectsUnchecked (indexDesign d) snap es) as [after| | | |];
    cbn [next]; try reflexivity.
  destruct (partialIdentical after snap) eqn:Pid.
  - apply partialIdentical_spec in Pid. subst after.
    rewrite !indexedInformationCheckAt_eq, informationCheckAt_refl, N.ltb_irrefl.
    reflexivity.
  - unfold indexedInformationCheckAt. cbn [descend].
    destruct (infoCheckNode (treeDepth (treeData snap)) _ _ _ _); [|reflexivity].
    destruct (N.ltb (indexedKnownCountN snap) (indexedKnownCountN after)); [reflexivity|].
    destruct (infoCheckNode (treeDepth (treeData after)) _ _ _ _); reflexivity.
Qed.

Theorem indexedMergeEffects_eq d snap es :
  indexedMergeEffects (indexDesign d) snap es = mergeEffects d snap es.
Proof.
  unfold indexedMergeEffects, mergeEffects.
  rewrite indexedMergeEffectsUnchecked_eq.
  destruct (mergeEffectsUnchecked d snap es) as [after| | | |];
    cbn [next]; try reflexivity.
  rewrite !indexedInformationCheckAt_eq, !indexedKnownCountN_eq.
  unfold informationRankN.
  replace (N.of_nat (knownCount snap) <? N.of_nat (knownCount after))%N
    with (knownCount snap <? knownCount after).
  - reflexivity.
  - apply eq_true_iff_eq. rewrite N.ltb_lt, Nat.ltb_lt. lia.
Qed.

(* ===== Optimization #5: Pre-filtered indexedPartialOutputsBound ===== *)

Definition indexedOutputSpecs (ix : DesignIndex) : list (SymbolId * option Layout) :=
  let d := idx_source ix in
  map (fun row => let p := snd row in (port_internal p, ixShape ix (port_type p)))
    (dataOutputs d (rootInstance d)).

Definition indexedPartialOutputsBound (specs : list (SymbolId * option Layout))
    (snap : PartialHMap) : bool :=
  let vs := variables (treeData snap) in
  let ms := variables (treeMasks snap) in
  forallb (fun spec =>
    let k := symbolKey (fst spec) in
    match PositiveMap.find k vs, snd spec with
    | Some v, Some l =>
        match PositiveMap.find k ms with
        | None => conforms l v
        | Some mv =>
            let w := linearWidth v in
            let full := N.ones w in
            N.eqb (N.land (linearValue mv) full) full && conforms l v
        end
    | _, _ => false
    end) specs.

Lemma find_projectMap_empty vs ms k :
  PositiveMap.find k (projectMap vs ms) =
  match PositiveMap.find k vs with
  | None => None
  | Some v =>
      let m := match PositiveMap.find k ms with Some m => m | None => fullMask v end in
      if N.eqb (N.land m (fullMask v)) (fullMask v) then Some v else None
  end.
Proof.
  unfold projectMap. rewrite PositiveMap.fold_1.
  assert (H : forall (xs : list (positive * Value)) acc,
    NoDup (map fst xs) ->
    (In k (map fst xs) -> PositiveMap.find k acc = None) ->
    PositiveMap.find k (fold_left (fun a (kv : positive * Value) =>
      let m := match PositiveMap.find (fst kv) ms with Some m => m | None => fullMask (snd kv) end in
      if N.eqb (N.land m (fullMask (snd kv))) (fullMask (snd kv))
      then PositiveMap.add (fst kv) (snd kv) a else a) xs acc) =
    match find (fun kv => Pos.eqb (fst kv) k) xs with
    | Some (_, v) =>
        let m := match PositiveMap.find k ms with Some m => m | None => fullMask v end in
        if N.eqb (N.land m (fullMask v)) (fullMask v) then Some v else None
    | None => PositiveMap.find k acc
    end).
  { intro xs. induction xs as [|[j v] rest IH]; intros acc ND Hacc;
      cbn [fold_left find fst snd]; [reflexivity|].
    inversion ND as [|? ? NotIn ND']; subst.
    destruct (Pos.eqb j k) eqn:Eq.
    - apply Pos.eqb_eq in Eq. subst j.
      assert (NoneRest : find (fun kv => Pos.eqb (fst kv) k) rest = None).
      { destruct (find _ rest) as [[j' v']|] eqn:F; [|reflexivity].
        apply find_some in F as [InF EqF]. apply Pos.eqb_eq in EqF. cbn in EqF. subst j'.
        exfalso. apply NotIn. apply in_map_iff. exists (k, v'). auto. }
      assert (AccK : PositiveMap.find k acc = None) by (apply Hacc; now left).
      destruct (N.eqb (N.land _ _) _) eqn:Full.
      + rewrite IH by (exact ND' || (intro InR; exfalso; contradiction)).
        rewrite NoneRest. apply PositiveMap.gss.
      + rewrite IH by (exact ND' || (intro InR; exfalso; contradiction)).
        rewrite NoneRest. exact AccK.
    - assert (Ne : j <> k) by (intro E; subst; rewrite Pos.eqb_refl in Eq; discriminate).
      rewrite IH.
      + destruct (find _ rest) as [[j' v']|]; [reflexivity|].
        destruct (N.eqb _ _); [apply PositiveMap.gso; congruence | reflexivity].
      + exact ND'.
      + intro InR. destruct (N.eqb _ _); [rewrite PositiveMap.gso by congruence|];
          apply Hacc; now right. }
  assert (ND : NoDup (map fst (PositiveMap.elements vs))).
  { pose proof (PositiveMap.elements_3w vs) as NW.
    induction NW; [constructor|].
    constructor; [|exact IHNW].
    intro InM. apply in_map_iff in InM as [[j w] [E InE]]. cbn in E. subst j.
    apply H0. apply SetoidList.InA_alt. exists (fst x, w). split; [reflexivity | exact InE]. }
  rewrite H by (exact ND || (intro; apply PositiveMap.gempty)).
  destruct (find (fun kv => Pos.eqb (fst kv) k) (PositiveMap.elements vs))
    as [[j v]|] eqn:F.
  - apply find_some in F as [InF EqF]. apply Pos.eqb_eq in EqF. cbn in EqF. subst j.
    rewrite (PositiveMap.elements_complete vs k v InF). reflexivity.
  - destruct (PositiveMap.find k vs) as [v|] eqn:FV; [|apply PositiveMap.gempty].
    apply PositiveMap.elements_correct in FV.
    pose proof (find_none _ _ F (k, v) FV) as NE. cbn in NE.
    rewrite Pos.eqb_refl in NE. discriminate.
Qed.

Theorem indexedPartialOutputsBound_eq d snap :
  indexedPartialOutputsBound (indexedOutputSpecs (indexDesign d)) snap = partialOutputsBound d snap.
Proof.
  unfold indexedPartialOutputsBound, indexedOutputSpecs, partialOutputsBound,
    partialNode, outputsBound, dataOutputs.
  change (idx_source (indexDesign d)) with d.
  destruct (treeData snap) as [vs cs].
  destruct (treeMasks snap) as [ms mcs].
  cbn [descend require next enter save variables own partialData partialMasks].
  induction (port_table d) as [|[pid p] rest IH]; [reflexivity|].
  cbn [filter map forallb fst snd].
  unfold rootInstance in *.
  destruct (instance_id_eq_dec (port_owner p) (ne_head (design_roots d))) as [E|D];
    [destruct (port_direction p) eqn:Dir; cbn [map forallb andb]; try exact IH | exact IH].
  rewrite IH. f_equal.
  rewrite ixShape_eq.
  unfold lookup. cbn [enter save variables own fullProjection partialData partialMasks].
  rewrite find_projectMap_empty.
  unfold PositiveMap.map. rewrite PositiveMap.gmapi. cbn [fst snd].
  destruct (PositiveMap.find (symbolKey (port_internal p)) vs) as [v|]; [|reflexivity].
  destruct (shapeOf d (port_type p)) as [l|];
    [|match goal with |- _ = match (if ?c then _ else _) with _ => _ end => destruct c; reflexivity end].
  unfold Masked.Storage.fullMask.
  destruct (PositiveMap.find (symbolKey (port_internal p)) ms) as [mv|]; cbn [option_map];
    rewrite (valueWidth_eq_linearWidth v).
  - destruct (N.eqb (N.land (linearValue mv) (N.ones (linearWidth v))) (N.ones (linearWidth v)));
      reflexivity.
  - rewrite N.land_diag, N.eqb_refl. reflexivity.
Qed.

(* ===== Hoisted indexedDesignCapacityN ===== *)

Definition indexedDesignCapacityN (ix : DesignIndex) : N :=
  let d := idx_source ix in
  (N.of_nat (List.length (instance_table d)) *
    fold_right (fun row n =>
      match ixShape ix (symbol_type (snd row)) with
      | Some layout => (sizeOf layout + n)%N | None => n end)
      0%N (symbol_table d))%N.

Theorem indexedDesignCapacityN_eq d :
  indexedDesignCapacityN (indexDesign d) = designCapacityN d.
Proof.
  unfold indexedDesignCapacityN, designCapacityN.
  change (idx_source (indexDesign d)) with d.
  f_equal. induction (symbol_table d) as [|[k decl] rest IH]; cbn [fold_right];
    [reflexivity|].
  rewrite ixShape_eq, IH. reflexivity.
Qed.

(* ===== Compiled Combinational Drivers & Round ===== *)

Inductive IndexedDriverBody :=
| IXContinuous (owner : InstanceId) (target : LValue) (value : Expr)
| IXProcess (payload : option (Process * list Span * list Span * PositiveMap.t N * PositiveMap.t N))
| IXInput (parent child : InstanceId) (id : PortId) (binding : PortBinding)
    (pin : option PortDecl) (layout : option Layout)
| IXOutput (parent child : InstanceId) (id : PortId) (binding : PortBinding)
    (pin : option PortDecl)
| IXExternal (parent child : InstanceId).

Record IndexedDriver := {
  indexed_driver_path : list InstanceId;
  indexed_driver_body : IndexedDriverBody
}.

Definition compileDriver ix (dr : LocatedDriver) : IndexedDriver :=
  let d := idx_source ix in
  {| indexed_driver_path := driver_path dr;
     indexed_driver_body := match driver_body dr with
     | ContinuousDriver owner c =>
         IXContinuous owner (continuous_target c) (continuous_value c)
     | ProcessDriver id =>
         IXProcess (match ixProcess ix id with
           | None => None
           | Some p =>
               let bw := bodyWrites d true p in
               let nw := bodyWrites d false p in
               Some (p, bw, nw, buildSpanMaskMap bw, buildSpanMaskMap nw)
           end)
     | InputDriver parent child id binding =>
         let pin := ixPin ix id in
         let layout := match pin with Some p => ixShape ix (port_type p) | None => None end in
         IXInput parent child id binding pin layout
     | OutputDriver parent child id binding =>
         IXOutput parent child id binding (ixPin ix id)
     | ExternalDriver parent child =>
         IXExternal parent child
     end |}.

Definition compileDrivers ix clocks selected :=
  map (compileDriver ix) (enumerateDrivers (idx_source ix) clocks selected).

Fixpoint indexedRunOutput ix childValue ctx := match ctx with
  | ChildResult i => indexedAtType ix i (Done childValue)
  | OutputConvert cv inner =>
      indexedCastResult ix cv (indexedRunOutput ix childValue inner) end.

Definition indexedCaptureOutput ix parent height env binding value :=
  match binding with
  | OutputValue target ctx =>
      take a <- indexedResolveTarget ix parent height env target;
      take v <- indexedRunOutput ix value ctx;
      take ignored <- indexedStore ix env a v;
      Done (Some (a, v))
  | OpenOutput _ => Done None
  | _ => Invalid
  end.

Lemma indexedCaptureOutput_eq d parent height env binding value :
  indexedCaptureOutput (indexDesign d) parent height env binding value =
  captureOutput d parent height env binding value.
Proof.
  destruct binding; cbn [indexedCaptureOutput captureOutput]; try reflexivity.
  rewrite indexedResolveTarget_eq.
  destruct (Masked.Statement.resolveTarget d parent height env target); cbn [next]; try reflexivity.
  (* indexedRunOutput_eq from IndexedComb — prove locally in 2 lines *)
  assert (RO : forall ctx, indexedRunOutput (indexDesign d) value ctx = runOutput d value ctx).
  { intro ctx. induction ctx; cbn [indexedRunOutput runOutput];
      [apply indexedAtType_eq | now rewrite IHctx, indexedCastResult_eq]. }
  rewrite RO.
  destruct (runOutput d value _); cbn [next]; try reflexivity.
  now rewrite indexedStore_eq.
Qed.

Definition indexedProcessEffect ix path height p bw nw bmap nmap env :=
  take result <- indexedActivateFootprintChecked ix height p bw nw bmap nmap env;
  match result with
  | ((after, written), []) =>
      Done (map (fun w => scoped path (fst w) (snd w)) written)
  | _ => Invalid
  end.

Lemma indexedProcessEffect_eq d path height p env :
  indexedProcessEffect (indexDesign d) path height p
    (bodyWrites d true p) (bodyWrites d false p)
    (buildSpanMaskMap (bodyWrites d true p)) (buildSpanMaskMap (bodyWrites d false p)) env =
  processEffect d path height p env.
Proof.
  unfold indexedProcessEffect, processEffect.
  now rewrite indexedActivateFootprintChecked_eq.
Qed.

Definition indexedRunDriver ix clocks etrs height (driver : IndexedDriver) snapshot
    : Result CombEffect :=
  let path := indexed_driver_path driver in
  take env <- partialNode path snapshot;
  match indexed_driver_body driver with
  | IXContinuous owner target value =>
      take a <- indexedResolveTarget ix owner height env target;
      take v <- indexedRunExpr ix owner height env value;
      take ignored <- indexedStore ix env a v;
      Done [scoped path a v]
  | IXProcess payload =>
      take ps <- require payload;
      let '(p, bw, nw, bmap, nmap) := ps in
      indexedProcessEffect ix path height p bw nw bmap nmap env
  | IXInput parent child _ binding pin layout =>
      take p <- require pin;
      take l <- require layout;
      take value <- match binding with
        | InputValue x => indexedRunExpr ix parent height env x
        | InputDefault x =>
            take sub <- partialNode (path ++ [child]) snapshot;
            indexedRunExpr ix child height sub x
        | _ => Invalid
        end;
      take v <- checked l value;
      Done [scoped (path ++ [child]) (RootAt l (InstanceSlot (port_internal p))) v]
  | IXOutput parent child _ binding pin =>
      take p <- require pin;
      take sub <- partialNode (path ++ [child]) snapshot;
      take value <- readPartial sub (InstanceSlot (port_internal p));
      take w <- indexedCaptureOutput ix parent height env binding value;
      Done (match w with Some (a, v) => [scoped path a v] | None => [] end)
  | IXExternal parent child =>
      take result <- maskedExternalCall (idx_source ix) clocks etrs height parent child path snapshot;
      Done (snd result)
  end.

Lemma indexedRunDriver_eq d clocks etrs height driver snapshot :
  indexedRunDriver (indexDesign d) clocks etrs height
    (compileDriver (indexDesign d) driver) snapshot =
  runDriver d clocks etrs height driver snapshot.
Proof.
  destruct driver as [path body].
  unfold indexedRunDriver, compileDriver, runDriver; cbn [driver_path driver_body
    indexed_driver_path indexed_driver_body].
  destruct (partialNode path snapshot) as [env| | | |]; cbn [next]; try reflexivity.
  destruct body as [owner c | id | parent child id binding |
    parent child id binding | parent child].
  - rewrite indexedResolveTarget_eq, indexedRunExpr_eq.
    destruct (Masked.Statement.resolveTarget d owner height env (continuous_target c)); cbn [next]; try reflexivity.
    destruct (Masked.Statement.runExpr d owner height env (continuous_value c)); cbn [next]; try reflexivity.
    now rewrite indexedStore_eq.
  - rewrite ixProcess_eq.
    destruct (table_lookup process_id_eq_dec id (process_table d)) as [p|];
      cbn [require next]; [apply indexedProcessEffect_eq | reflexivity].
  - rewrite ixPin_eq.
    destruct (table_lookup port_id_eq_dec id (port_table d)) as [p|];
      cbn [option_map require next stripPort port_type port_internal]; [|reflexivity].
    rewrite ixShape_eq.
    destruct (shapeOf d (port_type p)) as [l|]; cbn [require next]; [|reflexivity].
    destruct binding; cbn [next]; try reflexivity.
    + now rewrite indexedRunExpr_eq.
    + destruct (partialNode (path ++ [child]) snapshot); cbn [next]; try reflexivity.
      now rewrite indexedRunExpr_eq.
  - rewrite ixPin_eq.
    destruct (table_lookup port_id_eq_dec id (port_table d)) as [p|];
      cbn [option_map require next stripPort port_internal]; [|reflexivity].
    destruct (partialNode (path ++ [child]) snapshot); cbn [next]; try reflexivity.
    destruct (readPartial _ _); cbn [next]; try reflexivity.
    now rewrite indexedCaptureOutput_eq.
  - reflexivity.
Qed.

Definition indexedRound ix clocks etrs (drivers : list IndexedDriver) height snap :=
  Settling.finishRound (indexedMergeEffects ix) snap
    (map (fun driver => indexedRunDriver ix clocks etrs height driver snap) drivers).

Theorem indexedRound_eq d clocks etrs h snap :
  indexedRound (indexDesign d) clocks etrs
    (compileDrivers (indexDesign d) clocks (selectedExternal etrs)) h snap =
  round d clocks etrs h snap.
Proof.
  unfold indexedRound, compileDrivers, round, Settling.finishRound.
  change (idx_source (indexDesign d)) with d.
  rewrite map_map.
  assert (D : map (fun driver =>
      indexedRunDriver (indexDesign d) clocks etrs h
        (compileDriver (indexDesign d) driver) snap)
      (enumerateDrivers d clocks (selectedExternal etrs)) =
    map (fun driver => runDriver d clocks etrs h driver snap)
      (enumerateDrivers d clocks (selectedExternal etrs))).
  { apply map_ext. intro dr. apply indexedRunDriver_eq. }
  rewrite D, indexedMergeEffects_eq. reflexivity.
Qed.
