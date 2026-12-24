From Stdlib Require Import List Sorting.Permutation.
Require Import Cyclith.Check.Check.
From Cyclith.Activation.Exec Require Import HMap Operands Statement.
From Cyclith.Activation.Spec Require Import Storage Statement.
From Cyclith.Activation.Proofs Require Import StorageLaws Statement Locality.
From Cyclith.Runtime Require Import Edge.EdgePhase Trace.DriverRegions Trace.LaneExt
  Edge.LaneCommit Edge.ProcessPermutation.
Import ListNotations.

Lemma log_covered_typed d owner X ws : Forall (WritableLayout d owner) ws ->
  LogCovered d X ws -> LogWellTyped d owner ws.
Proof.
  intros T C. split; [exact T|]. intros w a i I L.
  destruct (C a i (ex_intro _ w (conj I L))) as [s [_ [_ [n [N _]]]]]. now exists n.
Qed.

Lemma process_equiv e f ws : EnvEquiv e f ->
  processTag e ws = processTag f ws /\ EnvEquiv (processNext e ws) (processNext f ws).
Proof.
  intro E. assert (A : ShapeOn ws e f).
  { intros a v pieces p _ _ _ _. unfold leafShape. now rewrite (readLeaf_equiv _ _ _ E). }
  pose proof (commit_shape_label _ _ _ A) as L. split; [exact L|].
  unfold processNext. destruct (commitWrites e ws) as [g| | | |] eqn:C.
  - destruct (commit_equiv e f ws g E C) as [other [D Q]]. now rewrite D.
  - destruct (commitWrites f ws); try discriminate; assumption.
  - destruct (commitWrites f ws); try discriminate; assumption.
  - destruct (commitWrites f ws); try discriminate; assumption.
  - destruct (commitWrites f ws); try discriminate; assumption.
Qed.

Section RegionCommit.
Context (d : TypedDesign) (owner : InstanceId) (W : WF d).

Lemma process_fits e ws f : EnvFits d owner e -> LogWellTyped d owner ws ->
  commitWrites e ws = Done f -> EnvFits d owner f.
Proof. intros F [T _]. exact (commit_fits d owner e ws f F T). Qed.

Theorem process_region_swap e a b : EnvFits d owner e ->
  LogWellTyped d owner a -> LogWellTyped d owner b -> LogRegionsDisjoint a b ->
  processTag e a = processTag (processNext e b) a /\
  processTag (processNext e a) b = processTag e b /\
  EnvEquiv (processNext (processNext e a) b) (processNext (processNext e b) a).
Proof.
  intros F X Y D. destruct (commitPair_swap d owner
    (fun e f => env_lane_ext d owner e f W)
    (fun k l key i n => lane_layout d owner k l key i n W)
    e a b W F X Y D) as [E [A B]]. exact (conj A (conj B E)).
Qed.

Theorem commitProcesses_lane_permutation e f logs logs' :
  EnvFits d owner e -> EnvFits d owner f -> EnvEquiv e f ->
  Forall (LogWellTyped d owner) logs -> ProcessRegionsDisjoint logs ->
  Permutation logs logs' ->
  EnvEquiv (fst (commitProcesses e logs)) (fst (commitProcesses f logs')) /\
  Permutation (snd (commitProcesses e logs)) (snd (commitProcesses f logs')).
Proof.
  intros E F Q G D P.
  destruct (commitProcesses_respects_equiv _ _ process_fits
    (fun e f ws _ _ _ => process_equiv e f ws) e f logs E F G Q) as [M R].
  destruct (commitProcesses_regions_permutation _ _ process_fits
    (fun e f ws _ _ _ => process_equiv e f ws) process_region_swap f logs logs' F G D P) as [N T].
  split; [intro k; rewrite M; apply N|now rewrite R].
Qed.

Theorem commitEdges_lane_permutation e f logs logs' :
  EnvFits d owner e -> EnvFits d owner f -> EnvEquiv e f ->
  Forall (LogWellTyped d owner) logs -> ProcessRegionsDisjoint logs ->
  Permutation logs logs' ->
  match commitEdges e logs,commitEdges f logs' with
  | Done x, Done y => EnvEquiv x y
  | x,y => failure x = failure y end.
Proof.
  intros E F Q G D P. unfold commitEdges.
  destruct (commitProcesses_lane_permutation e f logs logs' E F Q G D P) as [M R].
  destruct (commitProcesses e logs), (commitProcesses f logs'). cbn [fst snd] in M,R.
  apply aggregate_error_permutation in R.
  destruct (aggregate l), (aggregate l0); cbn [next]; try discriminate; auto.
Qed.

Theorem commit_projection_permutation e f logs logs' allowed :
  EnvFits d owner e -> EnvFits d owner f -> EnvEquiv e f ->
  Forall (LogWellTyped d owner) logs -> ProcessRegionsDisjoint logs ->
  Permutation logs logs' ->
  (take after <- commitEdges e logs; Done (projectValues allowed after)) =
  (take after <- commitEdges f logs'; Done (projectValues allowed after)).
Proof.
  intros E F Q G D P. pose proof (commitEdges_lane_permutation _ _ _ _ E F Q G D P) as R.
  destruct (commitEdges e logs), (commitEdges f logs'); try discriminate; try reflexivity.
  cbn [next]. f_equal. now apply projectValues_env_equiv.
Qed.
End RegionCommit.
