From Stdlib Require Import List FMapPositive.
Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Check.Drivers.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Exec.SzBits.
Require Import Cyclith.Activation.Exec.Operands.
Require Import Cyclith.Activation.Exec.Deposit.
Require Import Cyclith.Activation.Exec.Statement.
Require Import Cyclith.Activation.Spec.Storage.
Require Import Cyclith.Activation.Spec.Address.
Require Import Cyclith.Activation.Spec.Statement.
Require Import Cyclith.Activation.Proofs.Operands.
Require Import Cyclith.Runtime.Trace.DriverRegions.
Require Import Cyclith.Runtime.Trace.StoreView.
Require Import Cyclith.Runtime.Edge.ActivationOrder.
Import ListNotations.

Lemma freshFrame_idempotent e : freshFrame (freshFrame e) = freshFrame e.
Proof. reflexivity. Qed.

Lemma freshFrame_instance_lane e key bit s : slot key = InstanceSlot s ->
  readLane (freshFrame e) key bit = readLane e key bit.
Proof. intro K. unfold readLane, readLeaf. rewrite K. reflexivity. Qed.

Lemma freshFrame_local_lane e key bit s : slot key = LocalSlot s ->
  readLane (freshFrame e) key bit = None.
Proof.
  intro K. unfold readLane, readLeaf. rewrite K.
  unfold lookup, freshFrame. cbn [locals]. now rewrite PositiveMap.gempty.
Qed.

Lemma present_absent e s : ~ Present e s <-> lookup e (InstanceSlot s) = None.
Proof.
  unfold Present. destruct (lookup e (InstanceSlot s)) as [v|]; split;
    intros H; try reflexivity; try discriminate.
  - exfalso. apply H. eauto.
  - intros [v V]. discriminate.
Qed.

Theorem delta_to_view d owner X e f : Delta d owner X e f ->
  R d owner X (freshFrame e) (freshFrame f).
Proof.
  intros [E [F [L P]]]. constructor.
  - reflexivity.
  - exact E.
  - exact F.
  - intros key bit s K N. exact (L key bit N).
  - intro s. unfold Present.
    change (((exists v, lookup e (InstanceSlot s) = Some v) <->
            (exists v, lookup f (InstanceSlot s) = Some v)) \/ SlotCovered d X s).
    destruct (lookup e (InstanceSlot s)) as [v|] eqn:A;
      destruct (lookup f (InstanceSlot s)) as [w|] eqn:B.
    + left. split; intros _; eauto.
    + right. unfold SlotCovered. apply P. rewrite A,B. intuition discriminate.
    + right. unfold SlotCovered. apply P. rewrite A,B. intuition discriminate.
    + left. reflexivity.
Qed.

Theorem view_to_delta d owner X e f : R d owner X e f -> Delta d owner X e f.
Proof.
  intros [Loc E F L P]. split; [exact E|]. split; [exact F|]. split.
  - intros key bit N. destruct (slot key) as [s|s] eqn:K.
    + rewrite (freshFrame_instance_lane e key bit s K),
        (freshFrame_instance_lane f key bit s K) in N. exact (L key bit s K N).
    + rewrite (freshFrame_local_lane e key bit s K),
        (freshFrame_local_lane f key bit s K) in N. contradiction.
  - intros s N. destruct (P s) as [Same|Whole]; [|exact Whole].
    exfalso. apply N. rewrite <- !present_absent. tauto.
Qed.

(* Replay uses the view directly, so intermediate automatic frames need not
   be erased. Successful stores keep their locals synchronized. *)
Theorem commit_view_replay d owner X Y e f ws a :
  WF d -> R d owner X e f -> Disjoint X Y ->
  Forall (WritableLayout d owner) ws -> LogCovered d Y ws ->
  commitWrites e ws = Done a ->
  exists b, commitWrites f ws = Done b /\ R d owner X a b.
Proof.
  intros W V D T. revert e f V.
  induction T as [|[addr value] rest Typed T IH]; intros e f V Covered Run.
  - cbn [commitWrites] in Run. injection Run as <-. exists f. auto.
  - cbn [commitWrites] in Run. apply next_done in Run.
    destruct Run as [mid [Store Tail]].
    assert (Root : RootTyped d owner addr).
    { destruct addr as [l k| |]; cbn [RootTyped]; try exact I.
      destruct k; [exact Typed|exact I]. }
    assert (Target : TargetCovered d Y addr value).
    { intros key bit s K Hit. apply Covered. exists (addr,value).
      split; [now left|exact Hit]. }
    pose proof (store_simulation d owner X Y e f addr value
      (proj1 (proj1 W)) V Root D Target) as Sim.
    rewrite Store in Sim.
    destruct (store f addr value) as [other| | | |] eqn:Other;
      cbn [SameResult] in Sim; try contradiction.
    assert (CoveredTail : LogCovered d Y rest).
    { intros key bit [w [Member Hit]]. apply Covered. exists w.
      split; [now right|exact Hit]. }
    destruct (IH mid other Sim CoveredTail Tail) as [b [Commit View]].
    exists b. split; [cbn [commitWrites]; now rewrite Other|exact View].
Qed.

Theorem commit_delta_replay d owner X Y e f ws a :
  WF d -> Delta d owner X e f -> Disjoint X Y ->
  Forall (WritableLayout d owner) ws -> LogCovered d Y ws ->
  commitWrites (freshFrame e) ws = Done (freshFrame a) ->
  exists b, commitWrites (freshFrame f) ws = Done (freshFrame b) /\
    Delta d owner X a b.
Proof.
  intros W Change D T Covered Run.
  destruct (commit_view_replay d owner X Y (freshFrame e) (freshFrame f)
    ws (freshFrame a) W (delta_to_view d owner X e f Change) D T Covered Run)
    as [b [Commit View]].
  assert (Fresh : freshFrame b = b).
  { pose proof (view_locals _ _ _ _ _ View) as L.
    destruct b as [ownB localsB]. unfold freshFrame in *. cbn [locals] in L.
    now rewrite <- L. }
  exists b. split; [now rewrite Fresh|].
  pose proof (view_to_delta d owner X (freshFrame a) b View) as Result.
  unfold Delta in *. cbn [freshFrame] in *. exact Result.
Qed.
