From Stdlib Require Import List Lia Bool.
Require Import Cyclith.Runtime.Trace.DriverRegions.
Require Import Cyclith.Check.Drivers.
Require Import Cyclith.Activation.Proofs.Eval.
Require Import Cyclith.Activation.Exec.Deposit.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Exec.Value.
Require Import Cyclith.Activation.Exec.SzBits.
Require Import Cyclith.Activation.Exec.Operands.
Require Import Cyclith.Activation.Spec.Storage.
Require Import Cyclith.Activation.Spec.Address.
Require Import Cyclith.Activation.Spec.Deposit.
Require Import Cyclith.Activation.Spec.Statement.
Require Import Cyclith.Activation.Proofs.StorageLaws.
Require Import Cyclith.Activation.Proofs.Deposit.
Require Import Cyclith.Activation.Proofs.Operands.
Require Import Cyclith.Activation.Proofs.Statement.
Import ListNotations.

(* Locals are deliberately not constrained by EnvFits. *)
Definition SpansCover d (xs : list Span) key bit :=
  exists x, In x xs /\ SpanLane d x key bit.

Definition SlotCovered d xs s := forall key bit n,
  slot key = InstanceSlot s -> laneCoordinate d key bit = Some n ->
  SpansCover d xs key bit.

Definition Present e s := exists v, lookup e (InstanceSlot s) = Some v.

Record R d owner (xs : list Span) e f : Prop := {
  view_locals : locals e = locals f;
  view_left_fits : EnvFits d owner (freshFrame e);
  view_right_fits : EnvFits d owner (freshFrame f);
  view_lanes : forall key bit s, slot key = InstanceSlot s ->
    readLane e key bit <> readLane f key bit -> SpansCover d xs key bit;
  view_presence : forall s, (Present e s <-> Present f s) \/ SlotCovered d xs s
}.

Definition TargetCovered d ys a v := forall key bit s,
  slot key = InstanceSlot s -> WriteTarget (a,v) key bit ->
  SpansCover d ys key bit.

Definition RootTyped d owner a := match a with
  | RootAt l (InstanceSlot s) => SlotLayout d owner (InstanceSlot s) l
  | _ => True
  end.

Lemma fits_leaf_offset l v path bit x : ValueFits l v ->
  leafAt path v = Some x -> (0 <= bit < Z.pos (szWidth x))%Z ->
  exists n, laneOffset l path bit = Some n.
Proof.
  revert l v. induction path as [|j tail IH]; intros [p|r el] [y|vs] F H B;
    cbn [ValueFits] in F; try contradiction;
    cbn [leafAt valueAt] in H; try discriminate.
  - injection H as <-. cbn [laneOffset]. rewrite <- F.
    rewrite (proj2 (Z.leb_le _ _) (proj1 B)),
      (proj2 (Z.ltb_lt _ _) (proj2 B)). exists bit. reflexivity.
  - destruct F as [L F]. unfold leafAt in H. cbn [valueAt] in H.
    destruct (nth_error vs j) as [v|] eqn:V;
      [|discriminate].
    assert (J : (N.of_nat j < extent r)%N).
    { assert ((j < length vs)%nat) by (apply nth_error_Some; congruence). lia. }
    destruct (IH el v) as [n N]; [|exact H|exact B|].
    + rewrite Forall_forall in F. apply F. now apply nth_error_In in V.
    + cbn [laneOffset]. rewrite (proj2 (N.ltb_lt _ _) J), N.
      exists (Z.of_nat j * Z.of_N (sizeOf el) + n)%Z. reflexivity.
Qed.

Lemma fits_leaf_shape l v w path : ValueFits l v -> ValueFits l w ->
  option_map szWidth (leafAt path v) = option_map szWidth (leafAt path w).
Proof.
  revert l v w. induction path as [|j path IH]; intros [p|r el] [x|xs] [y|ys] A B;
    cbn [ValueFits] in A,B; try contradiction;
    unfold leafAt; cbn [valueAt option_map]; try congruence; try reflexivity.
  destruct A as [LA A], B as [LB B].
  destruct (nth_error xs j) as [v|] eqn:X,
    (nth_error ys j) as [w|] eqn:Y.
  - apply IH with (l:=el).
    + rewrite Forall_forall in A. apply A. now apply nth_error_In in X.
    + rewrite Forall_forall in B. apply B. now apply nth_error_In in Y.
  - apply nth_error_None in Y.
    assert ((j < length xs)%nat) by (apply nth_error_Some; congruence). lia.
  - apply nth_error_None in X.
    assert ((j < length ys)%nat) by (apply nth_error_Some; congruence). lia.
  - reflexivity.
Qed.

Lemma instance_leaf_shape d owner e f key s :
  UniqueKeys (type_table d) ->
  EnvFits d owner (freshFrame e) -> EnvFits d owner (freshFrame f) ->
  slot key = InstanceSlot s -> (Present e s <-> Present f s) ->
  option_map szWidth (readLeaf e key) = option_map szWidth (readLeaf f key).
Proof.
  intros U EF FF K P. unfold readLeaf. rewrite K.
  destruct (lookup e (InstanceSlot s)) as [v|] eqn:E,
    (lookup f (InstanceSlot s)) as [w|] eqn:F.
  - destruct (EF (InstanceSlot s) v E) as [l [L A]],
      (FF (InstanceSlot s) w F) as [m [M B]].
    assert (l = m).
    { destruct L as [z [decl [D [Slot [h H]]]]],
        M as [z' [decl' [D' [Slot' [h' H']]]]].
      apply slotOf_instance_symbol in Slot, Slot'. subst z z'.
      assert (decl = decl') by congruence. subst decl'.
      exact (unique_layout _ _ _ _ _ _ U H H'). }
    subst m. now apply (fits_leaf_shape l).
  - exfalso. destruct (proj1 P (ex_intro _ v E)) as [w W]. congruence.
  - exfalso. destruct (proj2 P (ex_intro _ w F)) as [v V]. congruence.
  - reflexivity.
Qed.

Definition SameResult (P : Env -> Env -> Prop) (x y : Result Env) : Prop :=
  match x,y with
  | Done e, Done f => P e f
  | Missing, Missing | Invalid, Invalid | Unsafe, Unsafe | Exhausted, Exhausted => True
  | _,_ => False end.

Lemma writeLeaf_fresh_fits d owner e key y after :
  EnvFits d owner (freshFrame e) -> writeLeaf e key y = Some after ->
  EnvFits d owner (freshFrame after).
Proof.
  intros F H. unfold writeLeaf in H.
  destruct (lookup e (slot key)) as [v|] eqn:V; [|discriminate].
  destruct (replaceLeaf _ _ _) as [w|] eqn:W; [|discriminate].
  injection H as <-. destruct (slot key) as [s|s] eqn:K.
  - change (EnvFits d owner (bind (freshFrame e) (InstanceSlot s) w)).
    destruct (F (InstanceSlot s) v V) as [l [L Fits]].
    eapply bind_fits; eauto using replaceLeaf_fits.
  - exact F.
Qed.

Lemma deposit_fresh_fits d owner e ps after :
  EnvFits d owner (freshFrame e) -> deposit e ps = Done after ->
  EnvFits d owner (freshFrame after).
Proof.
  revert e. induction ps as [|p ps IH]; intros e F H; cbn [deposit] in H.
  - now injection H as <-.
  - apply next_done in H. destruct H as [mid [A B]]. apply (IH mid); [|exact B].
    apply deposited in A. destruct A as [x [_ [_ [_ [_ W]]]]].
    eapply writeLeaf_fresh_fits; eauto.
Qed.

Lemma store_fresh_fits d owner e a v after :
  EnvFits d owner (freshFrame e) -> RootTyped d owner a ->
  store e a v = Done after -> EnvFits d owner (freshFrame after).
Proof.
  intros F T H. destruct a as [l k|l base u|l aa]; cbn [store] in H;
    apply next_done in H; destruct H as [x [A B]].
  - apply checked_done in A. destruct A as [-> V]. injection B as <-.
    destruct k as [s|s]; [|exact F].
    change (EnvFits d owner (bind (freshFrame e) (InstanceSlot s) x)).
    eapply bind_fits; eauto.
  - eapply deposit_fresh_fits; eauto.
  - eapply deposit_fresh_fits; eauto.
Qed.

Lemma writeLeaf_same_locals e f key y z after other :
  locals e = locals f ->
  (forall s, slot key = LocalSlot s -> y = z) ->
  writeLeaf e key y = Some after -> writeLeaf f key z = Some other ->
  locals after = locals other.
Proof.
  intros L Y E F. unfold writeLeaf in E,F.
  destruct (lookup e (slot key)) as [v|] eqn:V; [|discriminate].
  destruct (replaceLeaf _ _ _) as [w|] eqn:W; [|discriminate].
  destruct (lookup f (slot key)) as [v'|] eqn:V'; [|discriminate].
  destruct (replaceLeaf (positions key) z v') as [w'|] eqn:W'; [|discriminate].
  injection E as <-. injection F as <-.
  destruct (slot key) as [s|s] eqn:K; [exact L|].
  cbn [bind locals]. rewrite L. f_equal. assert (v = v').
  { unfold lookup in V,V'. rewrite L in V. congruence. }
  subst v'. rewrite (Y s eq_refl) in W. congruence.
Qed.

Lemma deposit_same_locals e f ps after other :
  locals e = locals f -> deposit e ps = Done after ->
  deposit f ps = Done other -> locals after = locals other.
Proof.
  revert e f. induction ps as [|p ps IH]; intros e f L E F;
    cbn [deposit] in E,F.
  - injection E as <-. now injection F as <-.
  - apply next_done in E,F. destruct E as [mid [A B]], F as [next [C D]].
    eapply IH; [|exact B|exact D]. apply deposited in A,C.
    destruct A as [x [X [_ [_ [_ W]]]]], C as [y [Y [_ [_ [_ W']]]]].
    eapply writeLeaf_same_locals; [exact L| |exact W|exact W'].
    intros s K. assert (x = y); [|now subst y].
    unfold readLeaf in X,Y. rewrite K in X,Y.
    unfold lookup in X,Y. rewrite L in X. congruence.
Qed.

Lemma store_same_locals e f a v after other :
  locals e = locals f -> store e a v = Done after ->
  store f a v = Done other -> locals after = locals other.
Proof.
  intros L E F. destruct a as [l k|l base u|l aa]; cbn [store] in E,F;
    apply next_done in E,F; destruct E as [x [A B]], F as [y [C D]].
  - rewrite A in C. injection C as <-. injection B as <-. injection D as <-.
    destruct k; cbn [bind locals]; now rewrite L.
  - rewrite A in C. injection C as <-. eapply deposit_same_locals; eauto.
  - rewrite A in C. injection C as <-. eapply deposit_same_locals; eauto.
Qed.

Lemma writeLeaf_presence e key y after s : writeLeaf e key y = Some after ->
  (Present after s <-> Present e s).
Proof.
  unfold writeLeaf. destruct (lookup e (slot key)) as [v|] eqn:V;
    [|discriminate]. destruct (replaceLeaf _ _ _) as [w|]; [|discriminate].
  intros [= <-]. cbn [option_map]. unfold Present.
  destruct (slot key) as [t|t] eqn:K.
  - destruct (symbol_id_eq_dec t s) as [->|N].
    + rewrite lookup_bind. split; intros _; eauto.
    + rewrite lookup_other; [reflexivity|congruence].
  - rewrite lookup_other; [reflexivity|discriminate].
Qed.

Lemma deposit_presence e ps after s : deposit e ps = Done after ->
  (Present after s <-> Present e s).
Proof.
  revert e. induction ps as [|p ps IH]; intros e H; cbn [deposit] in H.
  - now injection H as <-.
  - apply next_done in H. destruct H as [mid [A B]].
    rewrite (IH mid B). apply deposited in A.
    destruct A as [x [_ [_ [_ [_ W]]]]]. now apply (writeLeaf_presence _ _ _ _ _ W).
Qed.

Lemma store_partial_presence e a v after s :
  (forall l k, a <> RootAt l k) -> store e a v = Done after ->
  (Present after s <-> Present e s).
Proof.
  intros N H. destruct a; [exfalso; eapply N; reflexivity| |];
    cbn [store] in H; apply next_done in H; destruct H as [ps [_ H]];
    now apply (deposit_presence _ _ _ _ H).
Qed.

Lemma fits_lane_offset l v key bit b : ValueFits l v ->
  (match leafAt (positions key) v with
   | Some x => if (0 <=? bit)%Z && (bit <? Z.pos (szWidth x))%Z
               then Some (lane (szValue x) bit) else None
   | None => None end) = Some b ->
  exists n, laneOffset l (positions key) bit = Some n.
Proof.
  intros F H. destruct (leafAt _ _) as [x|] eqn:E; [|discriminate].
  destruct (_ && _) eqn:B; [|discriminate].
  rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in B.
  eapply fits_leaf_offset; eauto.
Qed.

Lemma store_target_same e f a v e' f' key bit :
  store e a v = Done e' -> store f a v = Done f' ->
  WriteTarget (a,v) key bit -> readLane e' key bit = readLane f' key bit.
Proof.
  intros E F T. pose proof (store_effect _ _ _ _ E) as A.
  pose proof (store_effect _ _ _ _ F) as B.
  destruct a as [l k|l base u|l aa]; cbn [Stored WriteTarget fst snd] in *.
  - destruct A as [_ [A _]], B as [_ [B _]], T as [S _].
    unfold readLane, readLeaf. now rewrite S, A, B.
  - destruct A as [ps [P [A _]]], B as [qs [Q [B _]]].
    destruct T as [rs [p [T [I C]]]].
    apply placement_exact in P. apply placement_exact in Q.
    rewrite P in Q, T. injection Q as <-. injection T as <-.
    now rewrite (A p key bit I C), (B p key bit I C).
  - destruct A as [ps [P [A _]]], B as [qs [Q [B _]]].
    destruct T as [rs [p [T [I C]]]].
    apply placement_exact in P. apply placement_exact in Q.
    rewrite P in Q, T. injection Q as <-. injection T as <-.
    now rewrite (A p key bit I C), (B p key bit I C).
Qed.

Lemma store_off_target d owner e a v after key bit s :
  UniqueKeys (type_table d) ->
  EnvFits d owner (freshFrame e) -> RootTyped d owner a ->
  store e a v = Done after -> slot key = InstanceSlot s ->
  ~ WriteTarget (a,v) key bit ->
  readLane after key bit = readLane e key bit.
Proof.
  intros Unique Fits Ty S K Off. pose proof (store_effect _ _ _ _ S) as E.
  destruct a as [l k|l base u|l aa]; cbn [Stored WriteTarget fst snd] in *.
  - destruct E as [V [Hit Keep]]. destruct k as [t|t].
    + destruct (symbol_id_eq_dec t s) as [->|N].
      * assert (No : ~ exists n, laneOffset l (positions key) bit = Some n)
          by (intro H; apply Off; auto).
        assert (L : readLane after key bit = None).
        { unfold readLane, readLeaf. rewrite K, Hit.
          destruct (readLane (bind emptyEnv (InstanceSlot s) v) key bit) eqn:D.
          all: destruct (leafAt (positions key) v) as [x|] eqn:X;
            try reflexivity; destruct (_ && _) eqn:B; try reflexivity.
          all: exfalso; apply No; eapply fits_leaf_offset; eauto;
            now rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in B. }
        rewrite L. symmetry. destruct (readLane e key bit) as [b|] eqn:B;
          [|reflexivity]. exfalso. apply No.
        apply readLane_exact in B. destruct B as [x [X [Bounds _]]].
        unfold readLeaf in X. rewrite K in X.
        destruct (lookup e (InstanceSlot s)) as [old|] eqn:Old; [|discriminate].
        destruct (Fits (InstanceSlot s) old Old) as [l' [SL VF]].
        assert (l' = l).
        { destruct SL as [z [decl [D [Slot [h H]]]]].
          destruct Ty as [z' [decl' [D' [Slot' [h' H']]]]].
          apply slotOf_instance_symbol in Slot, Slot'. subst z z'.
          assert (decl = decl') by congruence. subst decl'.
          exact (unique_layout _ _ _ _ _ _ Unique H H'). }
        subst l'. eapply fits_leaf_offset; eauto.
      * unfold readLane, readLeaf. rewrite Keep; [reflexivity|]. rewrite K. congruence.
    + unfold readLane, readLeaf. rewrite Keep; [reflexivity|]. rewrite K. discriminate.
  - destruct E as [ps [P [_ Keep]]]. apply Keep. intros p I C. apply Off.
    exists ps,p. split; [now apply placement_exact|]. auto.
  - destruct E as [ps [P [_ Keep]]]. apply Keep. intros p I C. apply Off.
    exists ps,p. split; [now apply placement_exact|]. auto.
Qed.

Theorem store_lane_changes_covered d owner ys e a v after :
  UniqueKeys (type_table d) -> EnvFits d owner (freshFrame e) ->
  RootTyped d owner a -> TargetCovered d ys a v ->
  store e a v = Done after -> forall key bit s,
  slot key = InstanceSlot s ->
  readLane after key bit <> readLane e key bit -> SpansCover d ys key bit.
Proof.
  intros U F T C S key bit s K N. pose proof S as Original.
  destruct a as [l k|l base u|l aa].
  - destruct ((ltac:(decide equality; apply symbol_id_eq_dec) : forall a b : Slot, {a=b}+{a<>b}) k (slot key)) as [E|E].
    + destruct (laneOffset l (positions key) bit) as [n|] eqn:L.
      * eapply C; [exact K|]. split; [symmetry; exact E|]. eauto.
      * exfalso. apply N. eapply store_off_target; eauto.
        intros [_ [n H]]. congruence.
    + exfalso. apply N. eapply store_off_target; eauto. intros [H _]. congruence.
  - destruct (prepare (Within l base u) v) as [ps| | | |] eqn:P;
      cbn [store] in S; rewrite P in S; try discriminate.
    destruct (coverage_dec ps key bit) as [[p [I H]]|Off].
    + eapply C; [exact K|]. exists ps,p. auto.
    + exfalso. apply N. eapply (store_off_target d owner e (Within l base u) v after key bit s); eauto.
      intros [qs [p [Q [I H]]]]. cbn [fst snd] in Q.
      rewrite P in Q. injection Q as <-. exact (Off p I H).
  - destruct (prepare (Joined l aa) v) as [ps| | | |] eqn:P;
      cbn [store] in S; rewrite P in S; try discriminate.
    destruct (coverage_dec ps key bit) as [[p [I H]]|Off].
    + eapply C; [exact K|]. exists ps,p. auto.
    + exfalso. apply N. eapply (store_off_target d owner e (Joined l aa) v after key bit s); eauto.
      intros [qs [p [Q [I H]]]]. cbn [fst snd] in Q.
      rewrite P in Q. injection Q as <-. exact (Off p I H).
Qed.

(* A root's declaration layout must be the coordinate layout too. This
   explicitly exposes the only completeness assumption needed below. *)
Lemma instance_root_coordinate d owner s l key bit n :
  (forall t k, AtLayout d t k -> shapeOf d t = Some k) ->
  SlotLayout d owner (InstanceSlot s) l ->
  slot key = InstanceSlot s -> laneCoordinate d key bit = Some n ->
  laneOffset l (positions key) bit = Some n.
Proof.
  intros Complete [z [decl [D [Slot [h Layout]]]]] K C.
  apply slotOf_instance_symbol in Slot. subst z.
  unfold laneCoordinate in C. rewrite K, D, (Complete _ _ (ex_intro _ h Layout)) in C.
  exact C.
Qed.

Theorem store_presence_changes_covered d owner ys e a v after s :
  (forall t k, AtLayout d t k -> shapeOf d t = Some k) ->
  RootTyped d owner a -> TargetCovered d ys a v ->
  store e a v = Done after ->
  ~ (Present after s <-> Present e s) -> SlotCovered d ys s.
Proof.
  intros Complete T C S Difference. destruct a as [l k|l base u|l aa].
  - cbn [store] in S. apply next_done in S. destruct S as [x [_ H]].
    injection H as <-. destruct k as [t|t].
    + destruct (symbol_id_eq_dec t s) as [->|N].
      * intros key bit n K Coordinate. eapply C; [exact K|].
        split; [exact K|]. exists n.
        eapply instance_root_coordinate; eauto.
      * exfalso. apply Difference. unfold Present.
        rewrite lookup_other; [reflexivity|congruence].
    + exfalso. apply Difference. unfold Present.
      rewrite lookup_other; [reflexivity|discriminate].
  - exfalso. apply Difference. eapply store_partial_presence; [|exact S]. discriminate.
  - exfalso. apply Difference. eapply store_partial_presence; [|exact S]. discriminate.
Qed.

(* Strong, pointwise effect interface: target lanes do not depend on the
   initial value; every other instance lane is exactly preserved. *)
Theorem store_lane_effect d owner e f a v after other :
  UniqueKeys (type_table d) -> EnvFits d owner (freshFrame e) ->
  RootTyped d owner a -> store e a v = Done after ->
  store f a v = Done other -> forall key bit s,
  slot key = InstanceSlot s ->
  (WriteTarget (a,v) key bit -> readLane after key bit = readLane other key bit) /\
  (~ WriteTarget (a,v) key bit -> readLane after key bit = readLane e key bit).
Proof.
  intros U F T E G key bit s K. split.
  - eapply store_target_same; eauto.
  - eapply store_off_target; eauto.
Qed.

Lemma store_success_views d owner xs e f a v after other :
  UniqueKeys (type_table d) -> R d owner xs e f -> RootTyped d owner a ->
  store e a v = Done after -> store f a v = Done other ->
  R d owner xs after other.
Proof.
  intros U View T E F. destruct View as [L EF FF Lanes Presence]. constructor.
  - eapply store_same_locals; eauto.
  - exact (store_fresh_fits d owner e a v after EF T E).
  - exact (store_fresh_fits d owner f a v other FF T F).
  - intros key bit s K N.
    assert (Off : ~ WriteTarget (a,v) key bit).
    { intro Hit. apply N. eapply store_target_same; eauto. }
    rewrite (store_off_target _ _ _ _ _ _ _ _ _ U EF T E K Off),
      (store_off_target _ _ _ _ _ _ _ _ _ U FF T F K Off) in N.
    exact (Lanes key bit s K N).
  - intro s. destruct a as [l k|l base u|l aa].
    + cbn [store] in E,F. apply next_done in E,F.
      destruct E as [x [_ A]], F as [y [_ B]].
      injection A as <-. injection B as <-.
      destruct k as [t|t].
      * destruct (symbol_id_eq_dec t s) as [->|N].
        -- left. unfold Present. rewrite !lookup_bind. split; eauto.
        -- specialize (Presence s). unfold Present in *.
           rewrite !lookup_other by congruence. exact Presence.
      * specialize (Presence s). unfold Present in *.
        rewrite !lookup_other by discriminate. exact Presence.
    + rewrite (store_partial_presence e (Within l base u) v after s ltac:(intros; discriminate) E),
        (store_partial_presence f (Within l base u) v other s ltac:(intros; discriminate) F).
      apply Presence.
    + rewrite (store_partial_presence e (Joined l aa) v after s ltac:(intros; discriminate) E),
        (store_partial_presence f (Joined l aa) v other s ltac:(intros; discriminate) F).
      apply Presence.
Qed.

Lemma one_success_views d owner xs e f p after other :
  R d owner xs e f -> depositOne e p = Done after ->
  depositOne f p = Done other -> R d owner xs after other.
Proof.
  intros [L EF FF Lanes Presence] E F. constructor.
  - apply deposited in E,F.
    destruct E as [x [X [_ [_ [_ W]]]]], F as [y [Y [_ [_ [_ W']]]]].
    eapply writeLeaf_same_locals; [exact L| |exact W|exact W'].
    intros s K. assert (x = y); [|now subst y].
    unfold readLeaf in X,Y. rewrite K in X,Y.
    unfold lookup in X,Y. rewrite L in X. congruence.
  - apply deposited in E. destruct E as [x [_ [_ [_ [_ W]]]]].
    exact (writeLeaf_fresh_fits d owner e _ _ after EF W).
  - apply deposited in F. destruct F as [x [_ [_ [_ [_ W]]]]].
    exact (writeLeaf_fresh_fits d owner f _ _ other FF W).
  - intros key bit s K N. destruct (one_effect _ _ _ E) as [Hit Keep].
    destruct (one_effect _ _ _ F) as [Hit' Keep'].
    destruct (coverage_dec [p] key bit) as [[w [[I|[]] C]]|Off].
    + subst w. exfalso. apply N.
      now rewrite (Hit p key bit (or_introl eq_refl) C),
        (Hit' p key bit (or_introl eq_refl) C).
    + rewrite (Keep key bit Off), (Keep' key bit Off) in N.
      eapply Lanes; eauto.
  - intro s. apply deposited in E,F.
    destruct E as [x [_ [_ [_ [_ W]]]]], F as [y [_ [_ [_ [_ W']]]]].
    rewrite (writeLeaf_presence _ _ _ _ _ W), (writeLeaf_presence _ _ _ _ _ W').
    apply Presence.
Qed.

Lemma one_result_shape (P : Env -> Env -> Prop) e f p :
  option_map szWidth (readLeaf e (leaf (region p))) =
    option_map szWidth (readLeaf f (leaf (region p))) ->
  (forall after other, depositOne e p = Done after ->
    depositOne f p = Done other -> P after other) ->
  SameResult P (depositOne e p) (depositOne f p).
Proof.
  intros Shape Success.
  destruct (readLeaf e (leaf (region p))) as [x|] eqn:X,
    (readLeaf f (leaf (region p))) as [y|] eqn:Y;
    cbn [option_map] in Shape; try discriminate.
  2: unfold depositOne; rewrite X,Y; exact I.
  injection Shape as Width.
  assert (Guard : (Pos.eqb (szWidth (payload p)) (spanWidth (region p)) &&
      (0 <=? startBit (region p))%Z &&
      (bitLimit (region p) <=? Z.pos (szWidth x))%Z) =
    (Pos.eqb (szWidth (payload p)) (spanWidth (region p)) &&
      (0 <=? startBit (region p))%Z &&
      (bitLimit (region p) <=? Z.pos (szWidth y))%Z)) by congruence.
  unfold depositOne. cbn zeta. rewrite X,Y. cbn [fetch next]. rewrite Guard.
  destruct (Pos.eqb (szWidth (payload p)) (spanWidth (region p)) &&
      (0 <=? startBit (region p))%Z &&
      (bitLimit (region p) <=? Z.pos (szWidth y))%Z) eqn:B.
  - destruct (proj2 (writeLeaf_domain e (leaf (region p))
      (insertBits x (startBit (region p)) (payload p)))
      (ex_intro _ x (conj X eq_refl))) as [after A].
    destruct (proj2 (writeLeaf_domain f (leaf (region p))
      (insertBits y (startBit (region p)) (payload p)))
      (ex_intro _ y (conj Y eq_refl))) as [other C].
    rewrite A,C. cbn [require SameResult]. apply Success.
    + apply deposited. exists x. split; [exact X|].
      rewrite !andb_true_iff, Pos.eqb_eq, !Z.leb_le in Guard.
      tauto.
    + apply deposited. exists y. split; [exact Y|].
      rewrite !andb_true_iff, Pos.eqb_eq, !Z.leb_le in B. tauto.
  - exact I.
Qed.

Lemma piece_start_covered p : Covers (region p)
  (leaf (region p)) (startBit (region p)).
Proof.
  split; [reflexivity|]. unfold bitLimit. pose proof (Pos2Z.is_pos (spanWidth (region p))). lia.
Qed.

Lemma prepared_piece_shape d owner xs ys e f a v ps p :
  UniqueKeys (type_table d) -> R d owner xs e f -> Disjoint xs ys ->
  TargetCovered d ys a v ->
  (forall l k, a <> RootAt l k) -> prepare a v = Done ps -> In p ps ->
  option_map szWidth (readLeaf e (leaf (region p))) =
    option_map szWidth (readLeaf f (leaf (region p))).
Proof.
  intros U [L EF FF Lanes Presence] Disjoint Covered Nonroot Prep Member.
  destruct (slot (leaf (region p))) as [s|s] eqn:K.
  - apply (instance_leaf_shape d owner e f _ s U EF FF K).
    destruct (Presence s) as [Same|Whole]; [exact Same|].
    exfalso.
    assert (Target : WriteTarget (a,v) (leaf (region p)) (startBit (region p))).
    { destruct a.
      - exfalso. eapply Nonroot. reflexivity.
      - exists ps,p. split; [exact Prep|]. split; [exact Member|apply piece_start_covered].
      - exists ps,p. split; [exact Prep|]. split; [exact Member|apply piece_start_covered]. }
    destruct (Covered _ _ s K Target) as [y [Y [Slot [n [Coordinate Bounds]]]]].
    destruct (Whole _ _ n K Coordinate) as [x [X Lane]].
    apply (Disjoint x y X Y). eapply span_lane_overlap; [exact Lane|].
    split; [exact Slot|]. exists n. auto.
  - unfold readLeaf. rewrite K. unfold lookup. now rewrite L.
Qed.

Lemma deposit_simulation d owner xs ys a v ps e f :
  UniqueKeys (type_table d) -> Disjoint xs ys -> TargetCovered d ys a v ->
  (forall l k, a <> RootAt l k) -> prepare a v = Done ps ->
  R d owner xs e f ->
  SameResult (R d owner xs) (deposit e ps) (deposit f ps).
Proof.
  intros U D C N Prep. assert (Subset : forall p, In p ps -> In p ps) by auto.
  revert e f Subset. generalize ps at 1 3 4 as todo.
  induction todo as [|p todo IH]; intros e f Subset View; cbn [deposit].
  - exact View.
  - assert (Shape := prepared_piece_shape d owner xs ys e f a v ps p
      U View D C N Prep (Subset p (or_introl eq_refl))).
    pose proof (one_result_shape (R d owner xs) e f p Shape
      (fun after other E F => one_success_views d owner xs e f p after other View E F)) as One.
    destruct (depositOne e p), (depositOne f p); cbn [SameResult] in One;
      try contradiction; cbn [next SameResult]; try exact I.
    apply IH; [intros q Q; apply Subset; now right|exact One].
Qed.

Theorem store_simulation d owner xs ys e f a v :
  UniqueKeys (type_table d) -> R d owner xs e f ->
  RootTyped d owner a -> Disjoint xs ys -> TargetCovered d ys a v ->
  SameResult (R d owner xs) (store e a v) (store f a v).
Proof.
  intros U View T D C. destruct a as [l k|l base u|l aa].
  - cbn [store]. destruct (checked l v) as [x| | | |] eqn:Check;
      cbn [next SameResult]; try exact I.
    eapply store_success_views; [exact U|exact View|exact T| |];
      cbn [store]; rewrite Check; reflexivity.
  - cbn [store]. destruct (prepare (Within l base u) v) as [ps| | | |] eqn:Prep;
      cbn [next SameResult]; try exact I.
    eapply deposit_simulation; eauto. intros; discriminate.
  - cbn [store]. destruct (prepare (Joined l aa) v) as [ps| | | |] eqn:Prep;
      cbn [next SameResult]; try exact I.
    eapply deposit_simulation; eauto. intros; discriminate.
Qed.
