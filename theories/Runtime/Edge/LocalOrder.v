From Stdlib Require Import List Sorting.Permutation.
From Cyclith.Runtime Require Import Edge.RegionCommit Edge.EdgeTreeOrder Edge.ActivationOrder.
From Cyclith.Runtime Require Import Trace.DriverRegions Edge.LaneCommit
  Edge.ProcessPermutation Trace.LaneExt.
From Cyclith.Runtime Require Import Edge.NativeDelta Edge.NativeSimulation.
Require Import Cyclith.Check.Check.
From Cyclith.Activation.Spec Require Import Storage Statement.
From Cyclith.Activation.Proofs Require Import StorageLaws.
Import ListNotations.

(* The complete native state before flops projection and the local check. *)
Definition edgeLocalStateOrder d height snapshot ps : Result Env :=
  take runs <- activateEdges d height (enter snapshot) ps;
  commitEdges (freshFrame (fst runs)) (snd runs).

Section Native.
  Context (d : TypedDesign) (owner : InstanceId) (height : nat).
  Context (valid : StaticValid d).
  Let native_delta := fun p e a ws => runEdgeProcess_delta d height e p a ws owner (proj1 valid).
  Let native_simulation := fun p X e f => runEdgeProcess_simulation d owner height p X e f (proj1 valid).
  Lemma native_log : forall p e after ws,
    (exists id, In (id,p) (process_table d)) ->
    process_owner p = owner -> FrameFits d owner e ->
    runEdgeProcess d height e p = Done (after,ws) ->
    LogCovered d (bodyWrites d false p) ws /\ LogWellTyped d owner ws.
  Proof.
    intros p e after ws M O F A. apply and_comm.
    exact (runEdgeProcess_nba d height e p after ws owner (proj1 valid) M O F A).
  Qed.

  Lemma local_activation_rows : ActivationRows d owner (localEdgeRows d owner).
  Proof.
    split.
    - apply localEdgeRows_keys.
      pose proof (proj1 (proj1 valid)) as T.
      unfold WFTables in T. tauto.
    - eapply Forall_impl; [|apply localEdgeRows_members].
      intros r [R O]. split; [exact R|]. apply sameInstance_exact in O. symmetry; exact O.
  Qed.

  Lemma local_rowRuns_fits rows e :
    Forall (fun r : ProcessId * Process => In r (edgeRows d) /\ process_owner (snd r) = owner) rows ->
    FrameFits d owner e -> FrameFits d owner (fst (rowRuns d height e rows)).
  Proof.
    intro H. revert e. induction H as [|r rows [R O] H IH]; intros e F; [exact F|].
    rewrite rowRuns_cons. cbn [fst]. apply IH.
    eapply (activation_next_fits d owner height native_delta); eauto using edge_row_member.
  Qed.

  Lemma local_activation_fits rows e after logs :
    ActivationRows d owner rows -> FrameFits d owner e ->
    activateEdges d height e (map snd rows) = Done (after,logs) ->
    FrameFits d owner after.
  Proof.
    intros H F Run. pose proof (local_rowRuns_fits rows e) as Fits.
    specialize (Fits (proj2 H) F). rewrite rowRuns_native in Fits.
    unfold activateEdges in Run.
    destruct (activateProcesses d height e (map snd rows)) as [a labels]. cbn in *.
    destruct (aggregate labels); cbn in Run; try discriminate.
    now injection Run as <- <-.
  Qed.

  Theorem edgeLocalStateOrder_permutation snapshot ps :
    EnvFits d owner (enter snapshot) -> Permutation (localEdges d owner) ps ->
    match edgeLocalStateOrder d height snapshot (localEdges d owner),
          edgeLocalStateOrder d height snapshot ps with
    | Done e, Done f => EnvEquiv e f
    | a,b => failure a = failure b
    end.
  Proof.
    intros Fits P.
    destruct (localEdges_permutation_rows d owner ps P) as [rows [-> [R _]]].
    assert (F : FrameFits d owner (enter snapshot)) by (apply fresh_fits; exact Fits).
    pose proof local_activation_rows as H.
    pose proof (activateEdges_failure_permutation d owner height valid
      native_delta native_simulation _ _ (enter snapshot) H F R) as Fail.
    unfold edgeLocalStateOrder.
    change (localEdges d owner) with (map snd (localEdgeRows d owner)).
    destruct (activateEdges d height (enter snapshot) (map snd (localEdgeRows d owner)))
      as [[after logs]| | | |] eqn:A.
    - destruct (activateEdges_success_permutation d owner height valid
        native_delta native_simulation _ _ _ _ _ H F R A)
        as [after' [logs' [B [Equiv Perm]]]].
      rewrite B. cbn [next fst snd].
      destruct (activateEdges_success_logs d owner height valid native_delta
        (LogWellTyped d owner) native_log _ _ _ _ H F A) as [_ [Regions Typed]].
      eapply commitEdges_lane_permutation.
      + exact (proj1 valid).
      + exact (local_activation_fits _ _ _ _ H F A).
      + eapply local_activation_fits; [|exact F|exact B].
        eapply activation_rows_permutation; eauto.
      + exact Equiv.
      + exact Typed.
      + exact Regions.
      + exact Perm.
    - destruct (activateEdges d height (enter snapshot) (map snd rows));
        cbn [next failure] in *; congruence.
    - destruct (activateEdges d height (enter snapshot) (map snd rows));
        cbn [next failure] in *; congruence.
    - destruct (activateEdges d height (enter snapshot) (map snd rows));
        cbn [next failure] in *; congruence.
    - destruct (activateEdges d height (enter snapshot) (map snd rows));
        cbn [next failure] in *; congruence.
  Qed.

  Corollary edgeLocalStateOrder_failure snapshot ps :
    EnvFits d owner (enter snapshot) -> Permutation (localEdges d owner) ps ->
    failure (edgeLocalStateOrder d height snapshot ps) =
      failure (edgeLocalStateOrder d height snapshot (localEdges d owner)).
  Proof.
    intros F P. pose proof (edgeLocalStateOrder_permutation snapshot ps F P) as E.
    destruct (edgeLocalStateOrder d height snapshot (localEdges d owner)),
      (edgeLocalStateOrder d height snapshot ps); cbn [failure] in *; congruence.
  Qed.

  Corollary edgeLocalStateOrder_success snapshot ps after :
    EnvFits d owner (enter snapshot) -> Permutation (localEdges d owner) ps ->
    edgeLocalStateOrder d height snapshot (localEdges d owner) = Done after ->
    exists after', edgeLocalStateOrder d height snapshot ps = Done after' /\
      EnvEquiv after after'.
  Proof.
    intros F P Run.
    pose proof (edgeLocalStateOrder_permutation snapshot ps F P) as E.
    rewrite Run in E.
    destruct (edgeLocalStateOrder d height snapshot ps) as [after'| | | |] eqn:R;
      cbn [failure] in E; try discriminate.
    exists after'. auto.
  Qed.

  Theorem edgeLocalOrder_permutation snapshot ps :
    EnvFits d owner (enter snapshot) -> Permutation (localEdges d owner) ps ->
    edgeLocalOrder d owner height snapshot ps = edgeLocal d owner height snapshot.
  Proof.
    intros F P. pose proof (edgeLocalStateOrder_permutation snapshot ps F P) as E.
    assert (Factor : forall qs, edgeLocalOrder d owner height snapshot qs =
      (take after <- edgeLocalStateOrder d height snapshot qs;
       let update := projectValues (flopsKeyb d owner) after in
       if localCheck d owner (flopsKeyb d owner) update then Done update else Invalid)).
    { intro qs. unfold edgeLocalOrder, edgeLocalStateOrder.
      destruct (activateEdges d height (enter snapshot) qs); reflexivity. }
    rewrite <- edgeLocalOrder_canonical, !Factor.
    destruct (edgeLocalStateOrder d height snapshot (localEdges d owner)),
      (edgeLocalStateOrder d height snapshot ps); cbn [next failure] in *;
      try congruence.
    now rewrite (projectValues_env_equiv _ _ _ E).
  Qed.

  Corollary edgeLocalOrder_failure snapshot ps :
    EnvFits d owner (enter snapshot) -> Permutation (localEdges d owner) ps ->
    failure (edgeLocalOrder d owner height snapshot ps) =
      failure (edgeLocal d owner height snapshot).
  Proof. intros F P. now rewrite edgeLocalOrder_permutation. Qed.
End Native.
