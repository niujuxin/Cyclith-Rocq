From Stdlib Require Import List Lia.
Require Export Cyclith.Runtime.Trace.ExpressionView.
Require Import Cyclith.Runtime.Trace.LaneExt.
Require Import Cyclith.Runtime.Trace.DriverRegions.
Require Import Cyclith.Activation.Proofs.Eval.
From Cyclith.Activation.Exec Require Import Value SzBits HMap Operands.
From Cyclith.Activation.Spec Require Import Storage Bits.
From Cyclith.Activation.Proofs Require Import BitLaws StorageLaws Operands.
Import ListNotations.

Definition valueLane v path bit :=
  match leafAt path v with
  | Some x => if (0 <=? bit)%Z && (bit <? Z.pos (szWidth x))%Z
              then Some (lane (szValue x) bit) else None
  | None => None end.

Section ValueLanes.
Context (lanes_length : forall l v, ValueFits l v ->
  List.length (valueLanes v) = N.to_nat (sizeOf l)).

Lemma flat_lanes_nth l xs j v n : Forall (ValueFits l) xs ->
  nth_error xs j = Some v -> (n < N.to_nat (sizeOf l))%nat ->
  nth_error (flat_map valueLanes xs) (j * N.to_nat (sizeOf l) + n) =
  nth_error (valueLanes v) n.
Proof.
  intros F. revert j. induction F as [|x xs X F IH]; intros [|j] E B;
    cbn in E; try discriminate.
  - injection E as <-. cbn. rewrite nth_error_app1; auto.
    now rewrite (lanes_length l x X).
  - cbn [flat_map]. rewrite nth_error_app2.
    + rewrite (lanes_length l x X).
      replace (S j * N.to_nat (sizeOf l) + n - N.to_nat (sizeOf l))%nat
        with (j * N.to_nat (sizeOf l) + n)%nat by lia. now apply IH.
    + rewrite (lanes_length l x X). lia.
Qed.

Lemma value_lane_offset l path bit n v : ValueFits l v ->
  laneOffset l path bit = Some n ->
  valueLane v path bit = nth_error (valueLanes v) (Z.to_nat n).
Proof.
  revert path bit n v. induction l as [p|r el IH];
    intros path bit n [x|xs] F E; cbn [ValueFits] in F; try contradiction.
  - destruct path; cbn [laneOffset] in E; try discriminate.
    destruct (_ && _)%bool eqn:B; [|discriminate]. injection E as <-.
    apply andb_true_iff in B. destruct B as [B C].
    apply Z.leb_le in B. apply Z.ltb_lt in C.
    assert (Cx : (bit < Z.pos (szWidth x))%Z) by (now rewrite F).
    unfold valueLane. cbn [leafAt valueAt valueLanes].
    rewrite (proj2 (Z.leb_le _ _) B), (proj2 (Z.ltb_lt _ _) Cx).
    rewrite nth_error_nth' with (d := false).
    + rewrite toLSB_nth, Z2Nat.id by (rewrite ?F; lia). reflexivity.
    + rewrite toLSB_length,F. lia.
  - destruct F as [L F]. destruct path as [|j path]; cbn [laneOffset] in E; try discriminate.
    destruct (N.ltb_spec (N.of_nat j) (extent r)); [|discriminate].
    destruct (laneOffset el path bit) as [m|] eqn:M; [|discriminate]. injection E as <-.
    assert (J : (j < List.length xs)%nat) by lia.
    destruct (nth_error xs j) as [v|] eqn:V.
    2: { apply nth_error_None in V. lia. }
    pose proof (proj1 (Forall_forall _ _) F v (nth_error_In _ _ V)) as Fit.
    pose proof (laneOffset_bounds _ _ _ _ M) as Bounds.
    unfold valueLane at 1. unfold leafAt. cbn [valueAt]. rewrite V.
    fold (leafAt path v). fold (valueLane v path bit).
    rewrite (IH _ _ _ _ Fit M).
    cbn [valueLanes].
    replace (Z.to_nat (Z.of_nat j * Z.of_N (sizeOf el) + m))
      with (j * N.to_nat (sizeOf el) + Z.to_nat m)%nat by lia.
    symmetry. eapply flat_lanes_nth; eauto. lia.
Qed.

Lemma fitting_lane_coordinate l v n : ValueFits l v ->
  (n < N.to_nat (sizeOf l))%nat ->
  exists path bit, laneOffset l path bit = Some (Z.of_nat n).
Proof.
  revert v n. induction l as [p|r el IH]; intros [x|xs] n F B;
    cbn [ValueFits] in F; try contradiction.
  - exists [],(Z.of_nat n). cbn [laneOffset].
    assert (Lo : (0 <= Z.of_nat n)%Z) by lia.
    assert (Hi : (Z.of_nat n < Z.pos (packed_width p))%Z).
    { cbn [sizeOf] in B. unfold width in B. lia. }
    rewrite (proj2 (Z.leb_le _ _) Lo), (proj2 (Z.ltb_lt _ _) Hi). reflexivity.
  - destruct F as [L F].
    assert (S : (0 < N.to_nat (sizeOf el))%nat).
    { assert (P : (0 < sizeOf el)%N).
      { clear IH F L B. induction el as [p|rr el IH]; cbn [sizeOf].
        - unfold width. lia.
        - unfold extent. nia. }
      lia. }
    set (j := (n / N.to_nat (sizeOf el))%nat).
    set (k := (n mod N.to_nat (sizeOf el))%nat).
    assert (K : (k < N.to_nat (sizeOf el))%nat) by (apply Nat.mod_upper_bound; lia).
    assert (D : n = (j * N.to_nat (sizeOf el) + k)%nat).
    { unfold j,k. pose proof (Nat.div_mod n (N.to_nat (sizeOf el)) ltac:(lia)). lia. }
    assert (J : (N.of_nat j < extent r)%N).
    { cbn [sizeOf] in B. rewrite N2Nat.inj_mul in B. nia. }
    assert (Jl : (j < List.length xs)%nat) by lia.
    destruct (nth_error xs j) as [v|] eqn:V.
    2: { apply nth_error_None in V. lia. }
    destruct (IH v k (proj1 (Forall_forall _ _) F v (nth_error_In _ _ V)) K)
      as [path [bit E]].
    exists (j::path),bit. cbn [laneOffset].
    rewrite (proj2 (N.ltb_lt _ _) J),E. cbn. f_equal. lia.
Qed.
End ValueLanes.

Section EnvViews.
Context (lanes_length : forall l v, ValueFits l v ->
  List.length (valueLanes v) = N.to_nat (sizeOf l)).
Context (fitting_shape : forall l v u, ValueFits l v -> ValueFits l u ->
  valueShape v = valueShape u).
Context (fitting_fits : forall l v u, ValueFits l v -> ValueFits l u ->
  forall q, ValueFits q v <-> ValueFits q u).

Lemma whole_bounded d i t l v : shapeOf d t = Some l -> ValueFits l v ->
  BoundedView (Focus (Some (whole d i t)) false []) v.
Proof.
  intros T F. unfold BoundedView. cbn [baseSpan frozen].
  unfold whole. cbn [low high]. unfold bitsIn. rewrite T. intros _.
  rewrite (lanes_length l v F). lia.
Qed.

Theorem runRead_env_view d owner e f changes i t l : WF d ->
  EnvFits d owner (freshFrame e) -> EnvFits d owner (freshFrame f) ->
  locals e = locals f ->
  (forall key bit, readLane (freshFrame e) key bit <>
    readLane (freshFrame f) key bit ->
    exists s, In s changes /\ SpanLane d s key bit) ->
  (lookup e (InstanceSlot i) = None <-> lookup f (InstanceSlot i) = None) ->
  shapeOf d t = Some l ->
  ResultView (fun v u =>
    PartialView changes (Focus (Some (whole d i t)) false []) v u /\
    BoundedView (Focus (Some (whole d i t)) false []) v /\
    BoundedView (Focus (Some (whole d i t)) false []) u)
    (runRead d owner e i l) (runRead d owner f i l).
Proof.
  intros W E F Loc Diff Present T.
  assert (Same : forall v, ValueFits l v ->
    PartialView changes (Focus (Some (whole d i t)) false []) v v /\
    BoundedView (Focus (Some (whole d i t)) false []) v /\
    BoundedView (Focus (Some (whole d i t)) false []) v).
  { intros v V. split; [apply partial_refl|]. split; now apply whole_bounded with l. }
  unfold runRead. destruct (table_lookup symbol_id_eq_dec i (symbol_table d))
    as [decl|] eqn:D; cbn [require next]; [|constructor].
  destruct (static_value decl) as [c|] eqn:C.
  - destruct (materialize l (constant_payload c)) eqn:M; constructor.
    apply Same. eapply constant_layout. apply constant_exact. exact M.
  - destruct (slotOf owner i decl) as [k|] eqn:K; cbn [require next]; [|constructor].
    pose proof (slotOf_symbol _ _ _ _ K) as Symbol.
    destruct k as [j|j]; subst j.
    2: { assert (Local : lookup e (LocalSlot i) = lookup f (LocalSlot i)).
         { cbn [lookup]. now rewrite Loc. }
         rewrite Local. destruct (lookup f (LocalSlot i)) as [v|];
           cbn [fetch next]; [|constructor].
         unfold checked. destruct (conforms l v) eqn:V; constructor.
         apply Same. now apply conforms_exact. }
    destruct (lookup e (InstanceSlot i)) as [v|] eqn:V;
      destruct (lookup f (InstanceSlot i)) as [u|] eqn:U;
      try (exfalso; intuition discriminate); cbn [fetch next]; [|constructor].
    assert (Ve : lookup (freshFrame e) (InstanceSlot i) = Some v) by exact V.
    assert (Uf : lookup (freshFrame f) (InstanceSlot i) = Some u) by exact U.
    destruct (E _ _ Ve) as [q [Q A]], (F _ _ Uf) as [q' [Q' B]].
    pose proof (slot_layout_unique _ _ _ _ _ W Q Q') as Eq. subst q'.
    pose proof (fitting_fits q v u A B) as Fits.
    unfold checked. destruct (conforms l v) eqn:CV, (conforms l u) eqn:CU;
      try (exfalso; apply conforms_exact in CV; apply (Fits l) in CV;
        apply conforms_exact in CV; congruence);
      try (exfalso; apply conforms_exact in CU; apply (Fits l) in CU;
        apply conforms_exact in CU; congruence); constructor.
    apply conforms_exact in CV. apply conforms_exact in CU.
    split; [|split; eapply whole_bounded; eauto].
    constructor; [eapply fitting_shape; eauto|exact Fits|].
    intros n Unchanged.
    destruct (lt_dec (N.to_nat n) (N.to_nat (sizeOf q))) as [Inside|Outside].
    2: { transitivity (@None bool).
         - apply nth_error_None. rewrite (lanes_length q v A). lia.
         - symmetry. apply nth_error_None. rewrite (lanes_length q u B). lia. }
    destruct (fitting_lane_coordinate q v (N.to_nat n) A Inside) as [path [bit Offset]].
    pose proof (value_lane_offset lanes_length q path bit _ v A Offset) as LV.
    pose proof (value_lane_offset lanes_length q path bit _ u B Offset) as LU.
    rewrite Nat2Z.id in LV,LU. rewrite <- LV, <- LU.
    assert (Read : forall env val, lookup env (InstanceSlot i) = Some val ->
      readLane (freshFrame env) (Build_LeafAddr (InstanceSlot i) path) bit =
      valueLane val path bit).
    { intros env val H. unfold readLane,readLeaf,valueLane. cbn [slot positions].
      change (lookup (freshFrame env) (InstanceSlot i)) with (lookup env (InstanceSlot i)).
      now rewrite H. }
    rewrite <- (Read e v V), <- (Read f u U).
    assert (Dec : forall x y : option bool, {x=y}+{x<>y}) by (decide equality; decide equality).
    destruct (Dec (readLane (freshFrame e) (Build_LeafAddr (InstanceSlot i) path) bit)
      (readLane (freshFrame f) (Build_LeafAddr (InstanceSlot i) path) bit)) as [Eq|Ne]; [exact Eq|].
    exfalso. destruct (Diff _ _ Ne) as [s [S [Slot [m [Coord Bounds]]]]].
    apply Unchanged. cbn [MayDiffer whole low storage].
    assert (Storage : storage s = i) by (cbn [slot] in Slot; congruence).
    exists s. split; [exact S|]. split; [exact Storage|].
    unfold laneCoordinate in Coord. cbn [slot positions] in Coord. rewrite D in Coord.
    destruct Q as [sym [decl' [D' [K' L]]]].
    pose proof (slotOf_symbol _ _ _ _ K') as SI. cbn in SI. subst sym.
    assert (decl' = decl) by congruence. subst decl'.
    destruct (shapeOf d (symbol_type decl)) as [other|] eqn:Shape; [|discriminate].
    unfold shapeOf in Shape. apply layoutOf_sound in Shape.
    destruct L as [h L].
    assert (Layouts : q = other) by (eapply unique_layout; [exact (proj1 (proj1 W))|exact L|exact Shape]).
    subst other. rewrite Offset in Coord. injection Coord as <-. cbn [whole low]. lia.
Qed.
End EnvViews.
