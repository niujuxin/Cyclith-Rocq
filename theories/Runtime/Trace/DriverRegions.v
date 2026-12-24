From Stdlib Require Import List Lia.
Require Import Cyclith.Check.Drivers.
Require Import Cyclith.Activation.Proofs.StorageLaws.
Require Import Cyclith.Activation.Exec.Statement.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Exec.Value.
Require Import Cyclith.Activation.Exec.SzBits.
Require Import Cyclith.Activation.Exec.Deposit.
Require Import Cyclith.Activation.Spec.Address.
Require Import Cyclith.Activation.Spec.Deposit.
Require Import Cyclith.Activation.Spec.Storage.
Require Import Cyclith.Activation.Spec.Statement.
Require Import Cyclith.Activation.Spec.Rules.
Require Import Cyclith.Activation.Exec.Operands.
Require Import Cyclith.Activation.Proofs.Eval.
Import ListNotations.

(* Declaration-order array offsets, followed by LSB-relative packed lanes.
   Invalid paths and lanes have no coordinate. *)
Fixpoint laneOffset (l : Layout) (path : list nat) (i : Z) : option Z :=
  match l, path with
  | Packed p, [] =>
      if (0 <=? i)%Z && (i <? Z.pos (packed_width p))%Z then Some i else None
  | Unpacked r el, j :: rest =>
      if (N.of_nat j <? extent r)%N then
        option_map (fun n => (Z.of_nat j * Z.of_N (sizeOf el) + n)%Z)
          (laneOffset el rest i)
      else None
  | _, _ => None
  end.

(* The coordinate layout is fixed by the design, never chosen separately
   for the two logs. Local slots are deliberately outside shared drivers. *)
Definition laneCoordinate d a i : option Z :=
  match slot a with
  | LocalSlot _ => None
  | InstanceSlot s =>
      match table_lookup symbol_id_eq_dec s (symbol_table d) with
      | None => None
      | Some decl => match shapeOf d (symbol_type decl) with
        | None => None
        | Some l => laneOffset l (positions a) i
        end
      end
  end.

Definition SpanLane d (s : Span) a i :=
  slot a = InstanceSlot (storage s) /\
  exists n, laneCoordinate d a i = Some n /\
    (Z.of_N (low s) <= n < Z.of_N (high s))%Z.

Lemma span_lane_overlap d s t a i :
  SpanLane d s a i -> SpanLane d t a i -> Overlaps s t.
Proof.
  intros [S [n [N B]]] [T [m [M C]]].
  assert (storage s = storage t) by congruence.
  assert (n = m) by congruence. subst m.
  unfold Overlaps. split; [assumption|].
  split; apply N2Z.inj_lt; lia.
Qed.

(* Targets describe the complete root object, including initially absent
   bindings, or the prepared partial-write regions. No commit success or
   bodyWrites coverage is inferred here. *)
Definition WriteTarget (w : Address * Value) a i : Prop :=
  match fst w with
  | RootAt l k => slot a = k /\ exists n, laneOffset l (positions a) i = Some n
  | _ => exists pieces p, prepare (fst w) (snd w) = Done pieces /\
      In p pieces /\ Covers (region p) a i
  end.

Definition LogTarget (ws : Writes) a i :=
  exists w, In w ws /\ WriteTarget w a i.

Definition LogRegionsDisjoint (xs ys : Writes) :=
  forall a i, LogTarget xs a i -> ~ LogTarget ys a i.

(* This is an explicit conditional combinator, not a static soundness
   theorem for Access.targets or Access.bodyWrites. It is lane coverage,
   not whole-slot coverage, so separate lanes of one symbol are allowed. *)
Definition LogCovered d (spans : list Span) ws :=
  forall a i, LogTarget ws a i ->
    exists s, In s spans /\ SpanLane d s a i.

Theorem disjoint_spans_log_regions d xs ys a b :
  Disjoint xs ys -> LogCovered d xs a -> LogCovered d ys b ->
  LogRegionsDisjoint a b.
Proof.
  intros D A B leaf bit X Y.
  destruct (A _ _ X) as [s [S L]].
  destruct (B _ _ Y) as [t [T R]].
  exact (D s t S T (span_lane_overlap d s t leaf bit L R)).
Qed.

Theorem exclusive_drivers_log_regions_conditional d i j xs ys a b :
  ExclusiveDrivers d ->
  In (i,xs) (drivers d) -> In (j,ys) (drivers d) -> i <> j ->
  LogCovered d xs a -> LogCovered d ys b -> LogRegionsDisjoint a b.
Proof.
  intros D I J N. apply disjoint_spans_log_regions. exact (D i j xs ys I J N).
Qed.

Theorem no_cross_edge_race_log_regions_conditional d i j xs ys reached a b :
  NoCrossEdgeRace d ->
  In (i,xs) (blockers d) -> In (j,ys) (observers d) -> i <> j ->
  (forall s, In s reached -> Influences (combFlows d) xs s) ->
  LogCovered d reached a -> LogCovered d ys b -> LogRegionsDisjoint a b.
Proof.
  intros D I J N R. apply disjoint_spans_log_regions.
  intros s t S T. exact (D i j xs ys s t I J N (R s S) T).
Qed.

(* EnvFits connects declaration-order coordinates to actual existing
   leaves. The layout equality is explicit: EnvFits uses relational
   AtLayout, whereas Access uses the executable shapeOf. *)
Lemma laneOffset_present l v path i n :
  ValueFits l v -> laneOffset l path i = Some n ->
  exists x, leafAt path v = Some x /\ (0 <= i < Z.pos (szWidth x))%Z.
Proof.
  revert l v n. induction path as [|j rest IH]; intros [p|r el] [x|vs] n F;
    cbn [ValueFits] in F; try contradiction;
    cbn [laneOffset leafAt valueAt]; try discriminate.
  - destruct (_ && _) eqn:B; [|discriminate].
    intros _. exists x. split; [reflexivity|].
    rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in B. now rewrite F.
  - destruct F as [L F]. destruct (N.ltb_spec (N.of_nat j) (extent r)); [|discriminate].
    destruct (nth_error vs j) as [v|] eqn:E.
    + destruct (laneOffset el rest i) as [m|] eqn:M; [|discriminate].
      intros _. unfold leafAt. cbn [valueAt]. rewrite E.
      apply (IH el v m); [|exact M].
      rewrite Forall_forall in F. apply F. now apply nth_error_In in E.
    + apply nth_error_None in E. lia.
Qed.

Lemma env_fits_layout_coordinate_present d owner e a i n v l :
  EnvFits d owner e -> lookup e (slot a) = Some v ->
  (forall k, SlotLayout d owner (slot a) k -> k = l) ->
  laneOffset l (positions a) i = Some n ->
  exists x, readLeaf e a = Some x /\ (0 <= i < Z.pos (szWidth x))%Z.
Proof.
  intros F V U C. destruct (F _ _ V) as [k [K Fits]].
  specialize (U k K). subst k.
  destruct (laneOffset_present l v (positions a) i n Fits C) as [x [X B]].
  exists x. split; [unfold readLeaf; now rewrite V|exact B].
Qed.

Lemma slotOf_instance_symbol owner s decl t :
  slotOf owner s decl = Some (InstanceSlot t) -> s = t.
Proof.
  unfold slotOf. destruct (value_role decl), (symbol_owner decl);
    try discriminate.
  all: match goal with
       | |- context[instance_id_eq_dec ?x ?y] => destruct (instance_id_eq_dec x y)
       end; intros H; inversion H; reflexivity.
Qed.

Theorem env_fits_coordinate_present d owner e a i n v :
  UniqueKeys (type_table d) -> EnvFits d owner e ->
  lookup e (slot a) = Some v -> laneCoordinate d a i = Some n ->
  exists x, readLeaf e a = Some x /\ (0 <= i < Z.pos (szWidth x))%Z.
Proof.
  intros U F V C. unfold laneCoordinate in C.
  destruct (slot a) as [s|s] eqn:S; [|discriminate].
  destruct (table_lookup symbol_id_eq_dec s (symbol_table d)) as [decl|] eqn:D;
    [|discriminate].
  destruct (shapeOf d (symbol_type decl)) as [l|] eqn:L; [|discriminate].
  eapply env_fits_layout_coordinate_present; [exact F|rewrite S; exact V| |exact C].
  intros k [t [other [T [K [h H]]]]]. rewrite S in K.
  apply slotOf_instance_symbol in K. subst t.
  assert (other = decl) by congruence. subst other.
  unfold shapeOf in L. apply layoutOf_sound in L.
  exact (unique_layout _ _ _ _ _ _ U H L).
Qed.

Lemma laneOffset_bounds l path i n : laneOffset l path i = Some n ->
  (0 <= n < Z.of_N (sizeOf l))%Z.
Proof.
  revert l n. induction path as [|j rest IH]; intros [p|r el] n;
    cbn [laneOffset]; try discriminate.
  - destruct (_ && _) eqn:B; [|discriminate]. intros [= <-].
    rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in B.
    cbn [sizeOf width]. exact B.
  - destruct (N.ltb_spec (N.of_nat j) (extent r)); [|discriminate].
    destruct (laneOffset el rest i) as [m|] eqn:M; [|discriminate].
    intros [= <-]. specialize (IH el m M).
    cbn [sizeOf]. rewrite N2Z.inj_mul.
    assert (Z.of_nat j < Z.of_N (extent r))%Z by lia.
    pose proof (N2Z.is_nonneg (sizeOf el)). nia.
Qed.

Theorem checked_driver_logs_conditional d i j xs ys a b :
  checkDrivers d = Ok ->
  In (i,xs) (drivers d) -> In (j,ys) (drivers d) -> i <> j ->
  LogCovered d xs a -> LogCovered d ys b -> LogRegionsDisjoint a b.
Proof.
  intros C. apply exclusive_drivers_log_regions_conditional.
  now apply checkDrivers_sound.
Qed.

(* A concrete same-symbol lane rule. The endpoint may be shared; intervals
   are half-open, just like Access.Overlaps. *)
Theorem same_symbol_lanes_log_regions_conditional d s lo mid hi a b :
  LogCovered d [BitsOf s lo mid] a ->
  LogCovered d [BitsOf s mid hi] b -> LogRegionsDisjoint a b.
Proof.
  apply disjoint_spans_log_regions.
  intros x y [<-|[]] [<-|[]]. unfold Overlaps. cbn. lia.
Qed.

(* Unconditional coverage for a well-typed whole-symbol destination.
   The executable Access.whole span covers every lane in that root layout;
   no old binding is required. *)
Theorem whole_root_target_covered d s decl l ty v a i :
  table_lookup symbol_id_eq_dec s (symbol_table d) = Some decl ->
  shapeOf d (symbol_type decl) = Some l -> shapeOf d ty = Some l ->
  WriteTarget (RootAt l (InstanceSlot s),v) a i ->
  SpanLane d (whole d s ty) a i.
Proof.
  intros D L T [S [n N]]. split; [exact S|]. exists n. split.
  - unfold laneCoordinate. rewrite S, D, L. exact N.
  - unfold whole, bitsIn. cbn [low high]. rewrite T.
    exact (laneOffset_bounds l (positions a) i n N).
Qed.

Theorem exclusive_process_logs_conditional d p q a b :
  ExclusiveDrivers d -> In p (process_table d) -> In q (process_table d) ->
  fst p <> fst q ->
  LogCovered d (bodyWrites d false (snd p)) a ->
  LogCovered d (bodyWrites d false (snd q)) b -> LogRegionsDisjoint a b.
Proof.
  intros D P Q N. eapply (exclusive_drivers_log_regions_conditional d
    (ProcRow (fst p)) (ProcRow (fst q)));
    [exact D| | |].
  - unfold drivers. apply in_or_app. left. apply in_map_iff. exists p. auto.
  - unfold drivers. apply in_or_app. left. apply in_map_iff. exists q. auto.
  - congruence.
Qed.
