From Stdlib Require Import List Bool NArith Lia FMapPositive.
Require Export Cyclith.Runtime.Comb.ConcreteComb.
Require Import Cyclith.Check.Clock.
Require Import Cyclith.Check.Core.Layout.
Require Import Cyclith.Activation.Spec.Deposit.
Import ListNotations.

(** Binary capacities: no conversion of a layout width or of the capacity
    into a unary natural is used to compute this budget. The initial tree
    contribution includes arbitrary-depth opaque storage. *)
Fixpoint initialCapacityN (tree : HMap) : N :=
  let 'Node vs cs := tree in
  (PositiveMap.fold (fun _ v n => linearWidth v + n)%N vs 0%N +
   ((fix total (t : PositiveMap.tree HMap) : N :=
     match t with
     | PositiveMap.Leaf _ => 0%N
     | PositiveMap.Node l v r =>
         (total l + (match v with Some sub => initialCapacityN sub | None => 0%N end)
           + total r)%N
     end) cs))%N.
Definition designCapacityN d : N :=
  (N.of_nat (List.length (instance_table d)) *
    fold_right (fun row n =>
      match shapeOf d (symbol_type (snd row)) with
      | Some layout => (sizeOf layout + n)%N | None => n end)
      0%N (symbol_table d))%N.
Definition settlingCapacityN d initial : N :=
  (initialCapacityN (treeData initial) + designCapacityN d)%N.
Definition informationRankN snap : N := N.of_nat (knownCount snap).

(** This wrapper makes the capacity invariant explicit and executable.
    Range violations are hard Invalid, never outer-fuel exhaustion. The
    existing concrete round remains unchanged. *)
Definition capacityRound d clocks etrs height (capacity : N) snap :=
  take result <- round d clocks etrs height snap;
  if N.leb (informationRankN (fst result)) capacity then Done result else Invalid.
Definition settleCapacityFrom d clocks etrs height capacity n snap :=
  if N.leb (informationRankN snap) capacity then
    settleLoop partialIdentical (partialOutputsBound d)
      (capacityRound d clocks etrs height capacity) n snap
  else Invalid.
Definition runCapacityDesign d clocks (etrs : CombExternals) n height
    (initial : Result PartialHMap) : Result PartialHMap :=
  if uniqueInputTargets d && uniqueActivePortInternals d then
    take snap <- initial;
    settleCapacityFrom d clocks etrs height (settlingCapacityN d snap) n snap
  else Invalid.

Lemma capacityRound_success d clocks etrs height capacity snap after p :
  capacityRound d clocks etrs height capacity snap = Done (after,p) ->
  round d clocks etrs height snap = Done (after,p) /\
  (informationRankN after <= capacity)%N.
Proof.
  unfold capacityRound. destruct (round d clocks etrs height snap)
    as [[mid q]| | | |] eqn:R; cbn [next fst]; try discriminate.
  destruct (N.leb (informationRankN mid) capacity) eqn:B; [|discriminate].
  intro E; inversion E; subst. split; auto. now apply N.leb_le.
Qed.
Lemma capacityRound_strict d clocks etrs height capacity snap after p :
  capacityRound d clocks etrs height capacity snap = Done (after,p) ->
  partialIdentical after snap = false ->
  (informationRankN snap < informationRankN after)%N.
Proof.
  intros R E. apply capacityRound_success in R as [R B].
  assert (after <> snap).
  { intro H; subst. assert (partialIdentical snap snap = true)
      by (apply partialIdentical_spec; reflexivity). congruence. }
  pose proof (round_strict_growth _ _ _ _ _ _ _ R H).
  unfold informationRankN. lia.
Qed.
Lemma capacityRound_inner_exhaustion d clocks etrs height capacity snap :
  capacityRound d clocks etrs height capacity snap = Exhausted ->
  round d clocks etrs height snap = Exhausted.
Proof.
  unfold capacityRound. destruct (round d clocks etrs height snap)
    as [[mid p]| | | |] eqn:R; cbn [next]; try discriminate; auto.
  destruct (N.leb _ _); discriminate.
Qed.

(** Above the binary capacity bound, Exhausted can only originate inside a
    concrete round. The witness is reachable via successful checked rounds;
    it is not an arbitrary unrelated failing snapshot. *)
Theorem capacityLoop_no_outer_exhaustion d clocks etrs height capacity n snap :
  (informationRankN snap <= capacity)%N ->
  (capacity < informationRankN snap + N.of_nat n)%N ->
  settleLoop partialIdentical (partialOutputsBound d)
    (capacityRound d clocks etrs height capacity) n snap = Exhausted ->
  exists failed,
    Reachable (capacityRound d clocks etrs height capacity) snap failed /\
    round d clocks etrs height failed = Exhausted.
Proof.
  revert snap. induction n as [|n IH]; intros snap B F E.
  - cbn in F. lia.
  - cbn [settleLoop] in E.
    destruct (capacityRound d clocks etrs height capacity snap)
      as [[after p]| | | |] eqn:R; cbn [next fst snd] in E; try discriminate.
    + destruct (partialIdentical after snap) eqn:Q.
      * destruct p; [discriminate|]. destruct (partialOutputsBound d snap); discriminate.
      * pose proof (capacityRound_success _ _ _ _ _ _ _ _ R) as [_ A].
        pose proof (capacityRound_strict _ _ _ _ _ _ _ _ R Q) as G.
        assert (F' : (capacity < informationRankN after + N.of_nat n)%N).
        { rewrite Nat2N.inj_succ in F. lia. }
        destruct (IH after A F' E) as [failed [P X]].
        exists failed. split; [|exact X].
        eapply reachable_trans; [|exact P].
        eapply advance; [constructor|exact R].
    + exists snap. split; [constructor|].
      now apply (capacityRound_inner_exhaustion _ _ _ _ _ _ R).
Qed.

Corollary settleCapacityFrom_no_outer_exhaustion d clocks etrs height capacity n snap :
  (capacity < N.of_nat n)%N ->
  settleCapacityFrom d clocks etrs height capacity n snap = Exhausted ->
  exists failed,
    Reachable (capacityRound d clocks etrs height capacity) snap failed /\
    round d clocks etrs height failed = Exhausted.
Proof.
  intros F. unfold settleCapacityFrom.
  destruct (N.leb (informationRankN snap) capacity) eqn:B; [|discriminate].
  apply N.leb_le in B. apply capacityLoop_no_outer_exhaustion; auto. lia.
Qed.

Theorem runCapacityDesign_no_outer_exhaustion d clocks etrs height n initial :
  (settlingCapacityN d initial < N.of_nat n)%N ->
  runCapacityDesign d clocks etrs n height (Done initial) = Exhausted ->
  exists failed,
    Reachable (capacityRound d clocks etrs height (settlingCapacityN d initial))
      initial failed /\
    round d clocks etrs height failed = Exhausted.
Proof.
  intro F. unfold runCapacityDesign.
  destruct (uniqueInputTargets d && uniqueActivePortInternals d);
    cbn [next]; [|discriminate].
  now apply settleCapacityFrom_no_outer_exhaustion.
Qed.

Theorem capacityReachable_range d clocks etrs height capacity initial after :
  (informationRankN initial <= capacity)%N ->
  Reachable (capacityRound d clocks etrs height capacity) initial after ->
  (informationRankN after <= capacity)%N.
Proof.
  intros B R. induction R; [exact B|].
  now apply capacityRound_success in H as [_ H].
Qed.

(** A uniform successful-strict-step bound, with binary lengths and no
    endpoint-dependent capacity. *)
Inductive CapacityStrictChain d clocks etrs height capacity
    : N -> PartialHMap -> PartialHMap -> Prop :=
| capacityStrict_zero : forall s,
    CapacityStrictChain d clocks etrs height capacity 0%N s s
| capacityStrict_next : forall n start before after p,
    CapacityStrictChain d clocks etrs height capacity n start before ->
    capacityRound d clocks etrs height capacity before = Done (after,p) ->
    partialIdentical after before = false ->
    CapacityStrictChain d clocks etrs height capacity (N.succ n) start after.
Theorem capacityStrictChain_rank d clocks etrs height capacity n start after :
  CapacityStrictChain d clocks etrs height capacity n start after ->
  (informationRankN start + n <= informationRankN after)%N.
Proof.
  intro R. induction R; [lia|].
  pose proof (capacityRound_strict _ _ _ _ _ _ _ _ H H0). lia.
Qed.
Theorem capacityStrictChain_uniform_bound d clocks etrs height capacity n start after :
  (informationRankN start <= capacity)%N ->
  CapacityStrictChain d clocks etrs height capacity n start after ->
  (n <= capacity - informationRankN start)%N.
Proof.
  intros B R. pose proof (capacityStrictChain_rank _ _ _ _ _ _ _ _ R) as G.
  assert (informationRankN after <= capacity)%N.
  { induction R; [exact B|]. now apply capacityRound_success in H as [_ H]. }
  lia.
Qed.
Theorem settleCapacityFrom_sound d clocks etrs height capacity n snap settled :
  settleCapacityFrom d clocks etrs height capacity n snap = Done settled ->
  round d clocks etrs height settled = Done (settled,false) /\
  partialOutputsBound d settled = true /\
  (informationRankN settled <= capacity)%N.
Proof.
  unfold settleCapacityFrom.
  destruct (N.leb (informationRankN snap) capacity) eqn:B; [|discriminate].
  apply N.leb_le in B. intro E.
  apply settleLoop_sound in E as [R [F O]].
  - apply capacityRound_success in F as [F G]. auto.
  - intros a b H. now apply partialIdentical_spec.
Qed.
Corollary capacityLoop_successful_steps_no_exhaustion d clocks etrs height capacity n snap :
  (capacity < N.of_nat n)%N ->
  (forall failed,
    Reachable (capacityRound d clocks etrs height capacity) snap failed ->
    round d clocks etrs height failed <> Exhausted) ->
  settleCapacityFrom d clocks etrs height capacity n snap <> Exhausted.
Proof.
  intros B S E.
  destruct (settleCapacityFrom_no_outer_exhaustion _ _ _ _ _ _ _ B E)
    as [failed [R F]]. exact (S _ R F).
Qed.
