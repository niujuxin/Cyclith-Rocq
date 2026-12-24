From Stdlib Require Import List Bool Arith PeanoNat Lia Sorting.Permutation.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Exec.Operands.
Require Import Cyclith.Activation.Spec.Operands.
Require Import Cyclith.Activation.Spec.Statement.
Require Import Cyclith.Activation.Spec.Eval.
Import ListNotations.

(* The framework has no second expression/statement language. These are
   references into Cyclith's elaborated design, not replacement IR nodes. An
   external instance is one atomic driver; its descendants are not drivers. *)
Inductive CombDriver :=
| ContinuousDriver (owner : InstanceId) (item : Continuous)
| ProcessDriver (id : ProcessId)
| InputDriver (parent child : InstanceId) (port : PortId) (binding : PortBinding)
| OutputDriver (parent child : InstanceId) (port : PortId) (binding : PortBinding)
| ExternalDriver (parent child : InstanceId).

(* Integration boundary for the state and MTrs layers. An effect describes
   sparse writes, never the driver's saved snapshot. A missing or failing
   activation publishes no effect. Child next-state patches belong to the
   edge phase and must not be installed in the combinational snapshot. *)
Module EffectRuntime.
Record Runtime (Effect : Type) := {
  runtime_driver : Type;
  runtime_design : TypedDesign;
  runtime_etrs : InstanceId -> option (HMap -> HMap -> HMap * HMap);
  runtime_drivers : list runtime_driver;
  runtime_initial : Result HMap;
  runtime_run : nat -> runtime_driver -> HMap -> Result Effect;
  (* Height-free observations. An independent semantic certification still
     needs Cyclith's FiniteExecution / FiniteEval and atomic Missing deferral. *)
  runtime_observes : runtime_driver -> HMap -> Result Effect -> Prop;
  runtime_run_sound : forall height driver snapshot result,
    runtime_run height driver snapshot = result ->
    runtime_observes driver snapshot result;
  (* Check all writes jointly against the old snapshot. Overlap means Invalid
     (including duplicate targets); do not implement last-writer-wins. *)
  runtime_merge : HMap -> list Effect -> Result HMap;
  runtime_equal : HMap -> HMap -> bool;
  runtime_equal_spec : forall x y, runtime_equal x y = true <-> x = y;
  runtime_outputs_bound : HMap -> bool
}.

End EffectRuntime.
Export EffectRuntime.
Arguments runtime_design {Effect}.
Arguments runtime_etrs {Effect}.
Arguments runtime_driver {Effect}.
Arguments runtime_drivers {Effect}.
Arguments runtime_initial {Effect}.
Arguments runtime_run {Effect}.
Arguments runtime_observes {Effect}.
Arguments runtime_run_sound {Effect}.
Arguments runtime_merge {Effect}.
Arguments runtime_equal {Effect}.
Arguments runtime_equal_spec {Effect}.
Arguments runtime_outputs_bound {Effect}.
(* Hard errors form a commutative priority algebra. Missing is readiness,
   not an error rank. Every driver is evaluated before the rank is used. *)
Definition hardRank {A} (r : Result A) : nat :=
  match r with Invalid => 3 | Unsafe => 2 | Exhausted => 1 | _ => 0 end.
Fixpoint hardErrors {A} (rs : list (Result A)) : nat :=
  match rs with [] => 0 | r :: tail => Nat.max (hardRank r) (hardErrors tail) end.
Definition raiseHard {A} (rank : nat) : Result A :=
  match rank with 0 => Invalid | 1 => Exhausted | 2 => Unsafe | _ => Invalid end.
Fixpoint effects {Effect} (rs : list (Result Effect)) : list Effect :=
  match rs with
  | [] => []
  | Done patch :: tail => patch :: effects tail
  | _ :: tail => effects tail
  end.
Fixpoint pending {Effect} (rs : list (Result Effect)) : bool :=
  match rs with
  | [] => false
  | Missing :: _ => true
  | _ :: tail => pending tail
  end.

Lemma hardErrors_app A (xs ys : list (Result A)) :
  hardErrors (xs ++ ys) = Nat.max (hardErrors xs) (hardErrors ys).
Proof.
  induction xs as [|x xs IH]; simpl; [reflexivity|].
  rewrite IH, Nat.max_assoc. reflexivity.
Qed.

Theorem hardErrors_permutation A (xs ys : list (Result A)) :
  Permutation xs ys -> hardErrors xs = hardErrors ys.
Proof.
  intro H; induction H; simpl.
  - reflexivity.
  - now rewrite IHPermutation.
  - rewrite !Nat.max_assoc. now rewrite (Nat.max_comm (hardRank x) (hardRank y)).
  - now rewrite IHPermutation1, IHPermutation2.
Qed.

Lemma hardErrors_bound A (rs : list (Result A)) : hardErrors rs <= 3.
Proof.
  induction rs as [|r rs IH]; simpl; [auto|].
  apply Nat.max_lub; [destruct r; simpl; auto|exact IH].
Qed.

Lemma hardErrors_invalid A (rs : list (Result A)) :
  In Invalid rs -> hardErrors rs = 3.
Proof.
  induction rs as [|r rs IH]; simpl; [contradiction|].
  intros [->|H].
  - apply Nat.max_l; apply hardErrors_bound.
  - rewrite IH by exact H. apply Nat.max_r. destruct r; simpl; auto.
Qed.

Lemma no_hard_no_pending {Effect} (rs : list (Result Effect)) :
  hardErrors rs = 0 -> pending rs = false ->
  Forall (fun result => exists patch, result = Done patch) rs.
Proof.
  induction rs as [|r rs IH]; simpl; intros H P; [constructor|].
  assert (R : hardRank r = 0) by (pose proof (Nat.le_max_l (hardRank r) (hardErrors rs)); lia).
  assert (T : hardErrors rs = 0) by (pose proof (Nat.le_max_r (hardRank r) (hardErrors rs)); lia).
  destruct r; simpl in R,P; try discriminate.
  constructor; [eexists; reflexivity|now apply IH].
Qed.

Record Round := { round_state : HMap; round_pending : bool }.

Definition finishEffects {Effect} (merge : HMap -> list Effect -> Result HMap)
    snapshot rs : Result Round :=
  let merged := merge snapshot (effects rs) in
  match Nat.max (hardErrors rs) (hardRank merged) with
  | 0 => take after <- merged;
      Done {| round_state := after; round_pending := pending rs |}
  | rank => raiseHard rank
  end.
Definition finishRound {Effect} (rt : EffectRuntime.Runtime Effect) :=
  finishEffects (runtime_merge rt).

Definition observations {Effect} (rt : EffectRuntime.Runtime Effect) height snapshot :=
  map (fun driver => runtime_run rt height driver snapshot) (runtime_drivers rt).

Definition singleRound {Effect} (rt : EffectRuntime.Runtime Effect) height snapshot :=
  finishRound rt snapshot (observations rt height snapshot).

Lemma complete_round_all_done {Effect} (rt : EffectRuntime.Runtime Effect) snapshot rs after :
  finishRound rt snapshot rs =
    Done {| round_state := after; round_pending := false |} ->
  Forall (fun result => exists patch, result = Done patch) rs.
Proof.
  unfold finishRound, finishEffects.
  destruct (runtime_merge rt snapshot (effects rs)) as [merged| | | |];
    destruct (Nat.max _ _) as [|rank] eqn:H; simpl; try discriminate;
    try (destruct rank as [|[|rank]]; discriminate).
  intros E. injection E as _ P. eapply no_hard_no_pending; [|exact P].
  pose proof (Nat.le_max_l (hardErrors rs) (hardRank (Done merged))). lia.
Qed.

(* This equation is the Jacobi boundary: even the final driver's input is
   snapshot, independently of all earlier effects. *)
Lemma observations_snapshot {Effect} (rt : EffectRuntime.Runtime Effect) height snapshot :
  observations rt height snapshot =
  map (fun driver => runtime_run rt height driver snapshot) (runtime_drivers rt).
Proof. reflexivity. Qed.

Definition Observations {Effect} (rt : EffectRuntime.Runtime Effect) snapshot rs :=
  Forall2 (fun driver result => runtime_observes rt driver snapshot result)
    (runtime_drivers rt) rs.
Definition RoundStep {Effect} (rt : EffectRuntime.Runtime Effect) snapshot after : Prop := exists rs,
  Observations rt snapshot rs /\ finishRound rt snapshot rs = Done after.

Lemma observations_sound {Effect} (rt : EffectRuntime.Runtime Effect) height snapshot :
  Observations rt snapshot (observations rt height snapshot).
Proof.
  unfold Observations, observations. induction (runtime_drivers rt) as [|d ds IH].
  - constructor.
  - simpl. constructor; [eapply runtime_run_sound; reflexivity|exact IH].
Qed.

Lemma singleRound_sound {Effect} (rt : EffectRuntime.Runtime Effect) height snapshot after :
  singleRound rt height snapshot = Done after -> RoundStep rt snapshot after.
Proof.
  intro H. exists (observations rt height snapshot).
  split; [apply observations_sound|exact H].
Qed.

(* No bound occurs in the specification. The historical LFP predicate below
   requires reachability and completeness; order-theoretic leastness remains
   a separate obligation. *)
Inductive chain {Effect} (rt : EffectRuntime.Runtime Effect) (initial : HMap) : HMap -> Prop :=
| chain_initial : chain rt initial initial
| chain_round : forall before result,
    chain rt initial before -> RoundStep rt before result ->
    chain rt initial (round_state result).

Definition CompleteFixedPoint {Effect} (rt : EffectRuntime.Runtime Effect) settled : Prop :=
  RoundStep rt settled {| round_state := settled; round_pending := false |}.
Definition LFP {Effect} (rt : EffectRuntime.Runtime Effect) initial settled : Prop :=
  chain rt initial settled /\ CompleteFixedPoint rt settled.
Definition CombSettled {Effect} (rt : EffectRuntime.Runtime Effect) settled : Prop := exists initial,
  runtime_initial rt = Done initial /\ LFP rt initial settled /\
  runtime_outputs_bound rt settled = true.

(* Each successor permits one actual round, including the round that checks
   completeness at a fixed point. n and Activation height are independent. *)
Fixpoint settleLoop (step : HMap -> Result Round)
    (equal : HMap -> HMap -> bool) (outputs : HMap -> bool) n snapshot : Result HMap :=
  match n with
  | 0 => Exhausted
  | S rest =>
      take result <- step snapshot;
      if equal (round_state result) snapshot then
        if round_pending result then Missing
        else if outputs snapshot then Done snapshot else Missing
      else settleLoop step equal outputs rest (round_state result)
  end.
Definition settleFrom {Effect} (rt : EffectRuntime.Runtime Effect) n height snapshot :=
  settleLoop (singleRound rt height) (runtime_equal rt) (runtime_outputs_bound rt) n snapshot.
Definition settle {Effect} (rt : EffectRuntime.Runtime Effect) n height :=
  take initial <- runtime_initial rt; settleFrom rt n height initial.

Lemma settleFrom_sound {Effect} (rt : EffectRuntime.Runtime Effect) n height snapshot settled :
  settleFrom rt n height snapshot = Done settled ->
  LFP rt snapshot settled /\ runtime_outputs_bound rt settled = true.
Proof.
  revert snapshot settled. induction n as [|n IH]; intros snapshot settled H;
    cbn [settleFrom settleLoop] in H; [discriminate|].
  destruct (singleRound rt height snapshot) as [result| | | |] eqn:R;
    simpl in H; try discriminate.
  pose proof (singleRound_sound rt height snapshot result R) as S.
  destruct (runtime_equal rt (round_state result) snapshot) eqn:E.
  - apply runtime_equal_spec in E.
    destruct (round_pending result) eqn:P; [discriminate|].
    destruct (runtime_outputs_bound rt snapshot) eqn:O; [|discriminate].
    injection H as <-. split; [split; [constructor|]|exact O].
    unfold CompleteFixedPoint. destruct result as [after missing]. simpl in E,P.
    subst after missing. exact S.
  - specialize (IH _ _ H). destruct IH as [[C F] O]. split; [split; [|exact F]|exact O].
    clear H R E O F. remember (round_state result) as mid eqn:M in C.
    induction C as [|before next C IHC N].
    + subst mid. eapply chain_round; [constructor|exact S].
    + eapply chain_round; eauto.
Qed.

Theorem settle_sound {Effect} (rt : EffectRuntime.Runtime Effect) n height settled :
  settle rt n height = Done settled -> CombSettled rt settled.
Proof.
  unfold settle. destruct (runtime_initial rt) as [initial| | | |] eqn:I;
    simpl; try discriminate.
  intro H. apply settleFrom_sound in H. exists initial. tauto.
Qed.

Theorem stalled_missing {Effect} (rt : EffectRuntime.Runtime Effect) n height snapshot result :
  singleRound rt height snapshot = Done result ->
  round_state result = snapshot -> round_pending result = true ->
  settleFrom rt (S n) height snapshot = Missing.
Proof.
  intros R E P. cbn [settleFrom settleLoop]. rewrite R. simpl. rewrite E.
  assert (Q : runtime_equal rt snapshot snapshot = true).
  { apply runtime_equal_spec; reflexivity. }
  now rewrite Q, P.
Qed.

Theorem hard_error_immediate {Effect} (rt : EffectRuntime.Runtime Effect) n height snapshot rank :
  singleRound rt height snapshot = raiseHard rank ->
  settleFrom rt (S n) height snapshot = raiseHard rank.
Proof. intro R. cbn [settleFrom settleLoop]. rewrite R. destruct rank as [|[|[|rank]]]; reflexivity. Qed.

(* Merge failures and driver failures share the same hard-error algebra. *)
Theorem finishRound_hard_permutation {Effect} (rt : EffectRuntime.Runtime Effect) snapshot xs ys :
  runtime_merge rt snapshot (effects xs) = runtime_merge rt snapshot (effects ys) ->
  Permutation xs ys -> hardErrors xs <> 0 ->
  finishRound rt snapshot xs = finishRound rt snapshot ys.
Proof.
  intros M P H. unfold finishRound, finishEffects. rewrite M.
  rewrite <- (hardErrors_permutation _ _ _ P).
  assert (N : Nat.max (hardErrors xs)
    (hardRank (runtime_merge rt snapshot (effects ys))) <> 0).
  { pose proof (Nat.le_max_l (hardErrors xs)
      (hardRank (runtime_merge rt snapshot (effects ys)))). lia. }
  destruct (Nat.max _ _); [contradiction|reflexivity].
Qed.

Theorem finishRound_merge_invalid {Effect} (rt : EffectRuntime.Runtime Effect) snapshot rs :
  runtime_merge rt snapshot (effects rs) = Invalid ->
  finishRound rt snapshot rs = Invalid.
Proof.
  intro M. unfold finishRound, finishEffects. rewrite M. cbn [hardRank].
  rewrite Nat.max_r; [reflexivity|apply hardErrors_bound].
Qed.

Theorem finishRound_driver_invalid {Effect} (rt : EffectRuntime.Runtime Effect) snapshot rs :
  In Invalid rs -> finishRound rt snapshot rs = Invalid.
Proof.
  intro I. unfold finishRound, finishEffects. rewrite (hardErrors_invalid _ _ I).
  destruct (runtime_merge rt snapshot (effects rs)); reflexivity.
Qed.

Theorem finishRound_merge_valid_error {Effect} (rt : EffectRuntime.Runtime Effect) snapshot rs after rank :
  runtime_merge rt snapshot (effects rs) = Done after ->
  hardErrors rs = S rank -> finishRound rt snapshot rs = raiseHard (S rank).
Proof. intros M H. unfold finishRound, finishEffects. now rewrite M,H, Nat.max_0_r. Qed.

Corollary finishRound_unsafe_priority {Effect} (rt : EffectRuntime.Runtime Effect) snapshot rs after :
  runtime_merge rt snapshot (effects rs) = Done after ->
  hardErrors rs = 2 -> finishRound rt snapshot rs = Unsafe.
Proof. intros M H. exact (finishRound_merge_valid_error rt snapshot rs after 1 M H). Qed.
Corollary finishRound_exhausted_priority {Effect} (rt : EffectRuntime.Runtime Effect) snapshot rs after :
  runtime_merge rt snapshot (effects rs) = Done after ->
  hardErrors rs = 1 -> finishRound rt snapshot rs = Exhausted.
Proof. intros M H. exact (finishRound_merge_valid_error rt snapshot rs after 0 M H). Qed.

Lemma effects_permutation {Effect} (xs ys : list (Result Effect)) :
  Permutation xs ys -> Permutation (effects xs) (effects ys).
Proof.
  intro H. induction H; simpl.
  - constructor.
  - destruct x; simpl; auto using perm_skip.
  - destruct x, y; simpl; auto using perm_swap, Permutation_refl.
  - eapply Permutation_trans; eauto.
Qed.

Lemma pending_permutation {Effect} (xs ys : list (Result Effect)) :
  Permutation xs ys -> pending xs = pending ys.
Proof.
  intro H. induction H; simpl.
  - reflexivity.
  - destruct x; simpl; auto.
  - destruct x, y; reflexivity.
  - congruence.
Qed.

Theorem finishRound_permutation {Effect} (rt : EffectRuntime.Runtime Effect) snapshot xs ys :
  (forall ps qs, Permutation ps qs ->
    runtime_merge rt snapshot ps = runtime_merge rt snapshot qs) ->
  Permutation xs ys ->
  finishRound rt snapshot xs = finishRound rt snapshot ys.
Proof.
  intros M P. unfold finishRound, finishEffects.
  rewrite <- (hardErrors_permutation _ _ _ P).
  rewrite <- (pending_permutation _ _ P).
  rewrite (M _ _ (effects_permutation _ _ P)). reflexivity.
Qed.

(* Named adapter predicates keep concrete integration tied to Cyclith's native
   unbounded relations. No executable height is baked into either one. *)
Definition ProcessCompletes d (p : Process) snapshot after :=
  exists env, FiniteExecution d (process_owner p) (process_body p)
    (freshFrame (enter snapshot)) (FellThrough env) [] /\
    save snapshot env = after.
Definition ExpressionCompletes d owner snapshot expression value :=
  FiniteEval d owner (enter snapshot) expression value.
