From Stdlib Require Import List Bool.
Require Import Cyclith.Check.Check.
From Cyclith.Activation.Exec Require Import HMap Operands Deposit Statement.
From Cyclith.Activation.Spec Require Import Address Storage Statement Trace.
From Cyclith.Activation.Proofs Require Import StorageLaws Operands Statement.
From Cyclith.Runtime Require Import Trace.DriverRegions Edge.ActivationOrder Trace.StoreView
  Edge.LaneCommit Edge.RegionCommit Trace.LayoutBounds Trace.WriteCoverage Edge.EdgePhase
  Trace.TraceReplay Trace.BlockingCoverage.
Import ListNotations.

Lemma native_delta_trans d owner X e f g :
  Delta d owner X e f -> Delta d owner X f g -> Delta d owner X e g.
Proof.
  intros [E [F [L P]]] [_ [G [M Q]]].
  split; [exact E|]. split; [exact G|]. split.
  - intros a i N. destruct (option_eq_dec Bool.bool_dec
      (readLane (freshFrame e) a i) (readLane (freshFrame f) a i)) as [S|S].
    + apply M. congruence.
    + now apply L.
  - intros s N a i n K C.
    destruct (lookup e (InstanceSlot s)) eqn:A,
      (lookup f (InstanceSlot s)) eqn:B,
      (lookup g (InstanceSlot s)) eqn:D;
      try (exfalso; apply N; split; discriminate);
      try (exfalso; apply N; tauto).
    all: first [apply (P s ltac:(rewrite A,B; intuition discriminate) a i n K C) |
      apply (Q s ltac:(rewrite B,D; intuition discriminate) a i n K C)].
Qed.

Lemma native_store_delta d owner X e a v after :
  WF d -> WritableLayout d owner (a,v) ->
  (forall key bit, WriteTarget (a,v) key bit ->
    exists x, In x X /\ SpanLane d x key bit) ->
  EnvFits d owner (freshFrame e) -> store e a v = Done after ->
  Delta d owner X e after.
Proof.
  intros W T C F S.
  assert (Root : RootTyped d owner a).
  { destruct a as [l [s|s]| |]; cbn [RootTyped]; try exact I; exact T. }
  assert (Covered : TargetCovered d X a v) by (intros key bit s K H; exact (C key bit H)).
  split; [exact F|]. split.
  - exact (store_fresh_fits d owner e a v after F Root S).
  - split.
    + intros key bit N. destruct (slot key) as [s|s] eqn:K.
      * apply (store_lane_changes_covered d owner X e a v after
          (proj1 (proj1 W)) F Root Covered S key bit s K).
        intro Equal. apply N. unfold readLane, readLeaf in *.
        rewrite K in *. exact (eq_sym Equal).
      * exfalso. apply N. unfold readLane, readLeaf. rewrite K, !fresh_local. reflexivity.
    + intros s N key bit n K Coordinate.
      assert (Difference : ~ (Present after s <-> Present e s)).
      { intro P. apply N. unfold Present in P.
        destruct (lookup e (InstanceSlot s)), (lookup after (InstanceSlot s));
          split; intro H; try discriminate; try reflexivity;
          exfalso; first [destruct (proj1 P (ex_intro _ _ eq_refl)) as [? H']; discriminate |
            destruct (proj2 P (ex_intro _ _ eq_refl)) as [? H']; discriminate]. }
      eapply (store_presence_changes_covered d owner X e a v after s
        (fun t l => shape_complete d t l W) Root Covered S Difference key bit n K Coordinate).
Qed.

Lemma native_commit_delta_general d owner X ws e after :
  WF d -> Forall (WritableLayout d owner) ws -> LogCovered d X ws ->
  EnvFits d owner (freshFrame e) -> commitWrites e ws = Done after ->
  Delta d owner X e after.
Proof.
  intros W T. revert e after. induction T as [|[a v] ws T Ts IH]; intros e after C F Run.
  - cbn [commitWrites] in Run. injection Run as <-. now apply delta_refl.
  - cbn [commitWrites] in Run. apply next_done in Run. destruct Run as [mid [S Run]].
    assert (D : Delta d owner X e mid).
    { eapply native_store_delta; [exact W|exact T| |exact F|exact S].
      intros key bit Hit. apply C. exists (a,v). split; [now left|exact Hit]. }
    eapply native_delta_trans; [exact D|]. apply (IH mid after).
    + intros key bit [w [M H]]. apply C. exists w. split; [now right|exact H].
    + exact (proj1 (proj2 D)).
    + exact Run.
Qed.

Theorem commitWrites_delta d owner X ws e after :
  WF d -> Forall (WritableLayout d owner) ws -> LogCovered d X ws ->
  EnvFits d owner (freshFrame e) ->
  commitWrites (freshFrame e) ws = Done (freshFrame after) ->
  Delta d owner X e after.
Proof.
  intros W T C F Run.
  exact (native_commit_delta_general d owner X ws (freshFrame e)
    (freshFrame after) W T C F Run).
Qed.

Theorem runEdgeProcess_delta d height e p after ws owner :
  WF d -> (exists id, In (id,p) (process_table d)) -> process_owner p = owner ->
  EnvFits d owner (freshFrame e) ->
  runEdgeProcess d height e p = Done (after,ws) ->
  Delta d owner (bodyWrites d true p) e after.
Proof.
  intros W [id M] O F Run. subst owner.
  destruct (activation_traced _ _ _ _ _ _ Run) as [events Trace].
  pose proof (wf_process_stmt d id p W M) as Stmt.
  destruct (traced_blocking_covered d W _ _ _ _ _ _ Stmt Trace) as [T C].
  destruct (traced_activation_replay _ _ _ _ _ _ _ Trace) as [_ Replay].
  eapply commitWrites_delta; [exact W|exact T|exact C|exact F|].
  now apply blockingWrites_replay.
Qed.

Theorem runEdgeProcess_nba d height e p after ws owner :
  WF d -> (exists id, In (id,p) (process_table d)) -> process_owner p = owner ->
  EnvFits d owner (freshFrame e) ->
  runEdgeProcess d height e p = Done (after,ws) ->
  LogWellTyped d owner ws /\ LogCovered d (bodyWrites d false p) ws.
Proof.
  intros W [id M] O F Run. subst owner.
  destruct (activation_traced _ _ _ _ _ _ Run) as [events Trace].
  destruct (traced_nba_covered d W _ _ _ _ _ _
    (wf_process_stmt d id p W M) Trace) as [T C].
  split; [exact (log_covered_typed d (process_owner p) _ ws T C)|exact C].
Qed.
