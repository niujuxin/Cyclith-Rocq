From Stdlib Require Import List Lia.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Activation.Exec.Statement.
Require Import Cyclith.Runtime.Core.Initial.
Require Import Cyclith.Runtime.Core.Result.
Require Import Cyclith.Runtime.Edge.EdgePhase.
Require Import Cyclith.Activation.Proofs.Stability.
Require Import Cyclith.Activation.Proofs.Eval.
Require Import Cyclith.Activation.Proofs.Operands.
Import ListNotations.

(* Absence matters: an opaque node may not replace a native subtree. *)
Definition EdgeExternalExtends
    (x y : InstanceId -> option (Result FlopsUpdate)) : Prop :=
  (forall j u, x j = Some (Done u) -> y j = Some (Done u)) /\
  (forall j, x j = None -> y j = None).

(* Non-exhaustion of an aggregate is not non-exhaustion of its inputs.
   In particular Unsafe masks Exhausted, whereas Exhausted masks Missing. *)
Example edge_aggregate_unsafe_masks_exhausted :
  aggregate [@Exhausted unit; Unsafe] = Unsafe.
Proof. reflexivity. Qed.

Example edge_aggregate_exhausted_masks_missing :
  aggregate [@Missing unit; Exhausted] = Exhausted.
Proof. reflexivity. Qed.

Example edge_aggregate_not_refines :
  ~ Refines (aggregate [@Exhausted unit; Unsafe])
      (aggregate [@Invalid unit; Unsafe]).
Proof. unfold Refines. intro H. specialize (H ltac:(discriminate)). discriminate. Qed.

Lemma edge_aggregate_transport {A} (xs ys : list (Result A)) values :
  Forall2 (fun a b => forall v, a = Done v -> b = Done v) xs ys ->
  aggregate xs = Done values -> aggregate ys = Done values.
Proof.
  intro R. revert values. induction R; intros values Success.
  - exact Success.
  - cbn [aggregate] in Success. destruct x, (aggregate l) eqn:T; cbn in Success; try discriminate.
    injection Success as <-. cbn [aggregate]. rewrite (H _ eq_refl), (IHR _ eq_refl). reflexivity.
Qed.

Theorem runEdgeProcess_height_stable d n m e p :
  (n <= m)%nat -> runEdgeProcess d n e p <> Exhausted ->
  runEdgeProcess d n e p = runEdgeProcess d m e p.
Proof.
  intros L N. unfold runEdgeProcess, activate in *.
  pose proof (execution_stable d (process_owner p) n m (process_body p)
    (freshFrame e) L) as H.
  destruct (runStmt d (process_owner p) n (process_body p) (freshFrame e))
    eqn:E; cbn in N; try contradiction;
    unfold Refines in H; rewrite <- H by discriminate; reflexivity.
Qed.

Theorem runEdgeProcess_success_upward d n m e p result :
  (n <= m)%nat -> runEdgeProcess d n e p = Done result ->
  runEdgeProcess d m e p = Done result.
Proof.
  intros L H. rewrite <- (runEdgeProcess_height_stable d n m e p L);
    congruence.
Qed.

(* The rollback executor is lock-step on successful traces. We need no
   hypothesis about processes that the successful trace does not execute. *)
Lemma edge_execute_success {S P L} (a b : P -> S -> Result (S * L)) ps s logs :
  (forall p e v, a p e = Done v -> b p e = Done v) ->
  aggregate (snd (executeProcesses a s ps)) = Done logs ->
  executeProcesses b s ps = executeProcesses a s ps.
Proof.
  intros Step. revert s logs. induction ps as [|p ps IH]; intros s logs H;
    [reflexivity|].
  cbn [executeProcesses] in H |- *.
  destruct (a p s) as [[mid log]| | | |] eqn:A;
    destruct (executeProcesses a _ ps) as [last labels] eqn:T;
    cbn [snd next] in H.
  all: cbn [aggregate] in H.
  all: try (destruct (aggregate labels); discriminate).
  destruct (aggregate labels) eqn:G; cbn in H; try discriminate.
  rewrite (Step _ _ _ A). specialize (IH mid).
  rewrite T in IH. cbn [snd] in IH. specialize (IH _ G).
  now rewrite IH.
Qed.

Theorem activateEdges_success_upward d n m current ps result :
  (n <= m)%nat -> activateEdges d n current ps = Done result ->
  activateEdges d m current ps = Done result.
Proof.
  intros L. unfold activateEdges, activateProcesses.
  destruct (executeProcesses (fun p e => runEdgeProcess d n e p) current ps)
    as [after labels] eqn:E.
  destruct (aggregate labels) eqn:G; cbn [next]; try discriminate.
  intros H. pose proof (edge_execute_success
    (fun p e => runEdgeProcess d n e p)
    (fun p e => runEdgeProcess d m e p) ps current l
    (fun p e v => runEdgeProcess_success_upward d n m e p v L)) as T.
  rewrite E in T. cbn [snd] in T. specialize (T G).
  now rewrite T, G.
Qed.

Theorem edgeLocal_success_upward d owner n m snapshot update :
  (n <= m)%nat -> edgeLocal d owner n snapshot = Done update ->
  edgeLocal d owner m snapshot = Done update.
Proof.
  intros L. unfold edgeLocal.
  destruct (activateEdges d n (enter snapshot) (localEdges d owner)) eqn:E;
    cbn [next]; try discriminate.
  rewrite (activateEdges_success_upward _ _ _ _ _ _ L E). auto.
Qed.

Theorem edgeTree_success_upward d x y fuel n m owner settled update :
  EdgeExternalExtends x y -> (n <= m)%nat ->
  edgeTree d x fuel n owner settled = Done update ->
  edgeTree d y fuel m owner settled = Done update.
Proof.
  intros [Ext Absent] L. revert owner settled update.
  induction fuel as [|fuel IH]; intros owner settled update H;
    cbn [edgeTree] in H |- *.
  all: destruct (x owner) as [r|] eqn:X.
  - rewrite (Ext owner update ltac:(now rewrite <- H)). reflexivity.
  - discriminate.
  - rewrite (Ext owner update ltac:(now rewrite <- H)). reflexivity.
  - rewrite (Absent _ X).
    destruct (entry d owner) as [occ|] eqn:O; [|discriminate].
    remember ((take u <- edgeLocal d owner n settled; Done (owner,u)) ::
      map (fun j => take snapshot <- fetch (child settled j);
        take u <- edgeTree d x fuel n j snapshot; Done (j,u))
        (selected_children occ)) as xs.
    destruct (aggregate xs) as [values| | | |] eqn:A;
      cbn [next] in H; try discriminate.
    assert (T : aggregate
      ((take u <- edgeLocal d owner m settled; Done (owner,u)) ::
      map (fun j => take snapshot <- fetch (child settled j);
        take u <- edgeTree d y fuel m j snapshot; Done (j,u))
        (selected_children occ)) = Done values).
    { eapply edge_aggregate_transport; [subst xs|exact A]. constructor.
      - intros v V. apply next_done in V as [u [U V]].
        rewrite (edgeLocal_success_upward _ _ _ _ _ _ L U). exact V.
      - clear A H. induction (selected_children occ) as [|j js J];
          cbn [map]; constructor; [|exact J].
        intros v V. apply next_done in V as [snapshot [S V]].
        apply next_done in V as [u [U V]]. rewrite S. cbn [next].
        rewrite (IH _ _ _ U). exact V. }
    rewrite T. exact H.
Qed.

Theorem EdgePhase_success_upward d x y n m ports settled result :
  EdgeExternalExtends x y -> (n <= m)%nat ->
  EdgePhase d x n ports settled = Done result ->
  EdgePhase d y m ports settled = Done result.
Proof.
  intros Ext L. unfold EdgePhase.
  destruct (x (rootInstance d)) eqn:X; [discriminate|].
  rewrite (proj2 Ext _ X).
  destruct (edgeTree d x (length (instance_table d)) n (rootInstance d) settled)
    eqn:T; destruct (extractOutputs ports settled) eqn:O;
    cbn; try discriminate.
  rewrite (edgeTree_success_upward _ _ _ _ _ _ _ _ _ Ext L T).
  auto.
Qed.
