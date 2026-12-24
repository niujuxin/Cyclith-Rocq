From Stdlib Require Import List Sorting.Permutation FMapPositive.
Require Import Cyclith.Check.Check.
From Cyclith.Activation.Exec Require Import HMap Statement.
From Cyclith.Activation.Spec Require Import Storage Statement Trace.
From Cyclith.Activation.Proofs Require Import Statement StorageLaws.
From Cyclith.Runtime Require Export Edge.EdgeTreeOrder Edge.LocalOrder Edge.IsolatedEdges.
From Cyclith.Runtime Require Import Edge.ProcessPermutation Edge.ActivationOrder
  Trace.DriverRegions Edge.LaneCommit Trace.WriteCoverage Trace.BlockingCoverage.
Import ListNotations.

(* The relational specification quantifies over actual native derivations.
   It requires no choice of a trace-producing evaluator. *)
Definition isolatedLocal d owner snapshot records :=
  take after <- isolatedCommit (enter snapshot) records;
  let update := projectValues (flopsKeyb d owner) after in
  if localCheck d owner (flopsKeyb d owner) update then Done update else Invalid.

Definition attach (j : InstanceId) (r : Result FlopsUpdate) := take u <- r; Done (j,u).
Definition assembleEdges owner here children : Result FlopsUpdate :=
  take updates <- aggregate (attach owner here :: children);
  match updates with
  | [] => Invalid
  | (_,u)::rest => Done (fold_right (fun pair tree => install tree (fst pair) (snd pair)) u rest)
  end.

Fixpoint IsolatedTree d (external : InstanceId -> option (Result FlopsUpdate))
    (orders : InstanceId -> list Process) fuel h owner snapshot (result : Result FlopsUpdate) : Prop :=
  match external owner with
  | Some update => result = update
  | None => match fuel with
    | O => result = Invalid
    | S n => match entry d owner with
      | None => result = Invalid
      | Some occ => exists records children,
          IsolatedRuns d h (enter snapshot) (orders owner) records /\
          Forall2 (fun j r => match child snapshot j with
            | None => r = Missing
            | Some sub => exists u, IsolatedTree d external orders n h j sub u /\ r = attach j u
            end) (selected_children occ) children /\
          result = assembleEdges owner (isolatedLocal d owner snapshot records) children
      end
    end
  end.

Definition edgeOutputs ports settled (update : Result FlopsUpdate) : Result (FlopsUpdate * OutputsState) :=
  take both <- aggregate [update;extractOutputs ports settled];
  match both with [u;o] => Done (u,o) | _ => Invalid end.

Definition IsolatedEdgePhase d external orders h ports settled result :=
  match external (rootInstance d) with
  | Some _ => result = Invalid
  | None => exists u, IsolatedTree d external orders (length (instance_table d)) h
      (rootInstance d) settled u /\ result = edgeOutputs ports settled u
  end.

Lemma forall2_graph {A B} (R : A -> B -> Prop) (f : A -> B) xs ys :
  (forall x, In x xs -> forall y, R x y <-> y = f x) ->
  (Forall2 R xs ys <-> ys = map f xs).
Proof.
  intro G. split.
  - intro F. induction F as [|x y xs ys E F IH]; [reflexivity|]. cbn. f_equal.
    + now apply (G x (or_introl eq_refl)).
    + apply IH. intros z Z. apply G. now right.
  - intros ->. induction xs as [|x xs IH]; constructor.
    + now apply (G x (or_introl eq_refl)).
    + apply IH. intros z Z. apply G. now right.
Qed.

(* A successful submission can be flattened for the native last-lane law.
   The definition of isolatedCommit retains the per-process failure boundary. *)
Theorem isolatedCommit_native base records after : isolatedCommit base records = Done after ->
  exists logs, aggregate (map snd records) = Done logs /\
    Commits (freshFrame base) (replayBlocking records ++ concat logs) after.
Proof.
  unfold isolatedCommit. destruct (aggregate (map snd records)) as [logs| | | |];
    cbn [next]; try discriminate.
  destruct (commitWrites _ _) as [mid| | | |] eqn:C; cbn [next]; try discriminate.
  intro A. exists logs. split; [reflexivity|]. apply commit_exact. rewrite commit_append,C.
  cbn [next]. apply commit_exact. now apply commitEdges_success_native.
Qed.

Lemma isolated_typed d owner h base ps records logs : WF d ->
  Forall (fun p => (exists id, In (id,p) (process_table d)) /\ process_owner p = owner) ps ->
  IsolatedRuns d h base ps records -> map snd records = map Done logs ->
  Forall (WritableLayout d owner) (replayBlocking records ++ concat logs).
Proof.
  intros W Members Runs. revert logs Members. induction Runs as [|p [events tag] ps rs One Runs IH];
    intros [|ws logs] Members Eq; cbn [map snd] in Eq; try discriminate; [constructor|].
  injection Eq as E Rest. subst tag. apply Forall_cons_iff in Members.
  destruct Members as [[[id M] O] Tail]. unfold IsolatedRow in One.
  destruct (runEdgeProcess d h base p) as [[a log]| | | |]; try discriminate.
  destruct One as [E T]. cbn [fst snd] in E,T. injection E as <-.
  pose proof (wf_process_stmt d id p W M) as F.
  pose proof (proj1 (traced_blocking_covered d W _ _ _ _ _ _ F T)) as B.
  pose proof (proj1 (traced_nba_covered d W _ _ _ _ _ _ F T)) as N.
  rewrite O in B,N. specialize (IH logs Tail Rest).
  unfold replayBlocking in *. cbn [flat_map fst concat]. rewrite !Forall_app in *. tauto.
Qed.

Section Correctness.
Context (d : TypedDesign) (valid : StaticValid d).

Theorem isolatedLocal_exact owner h snapshot ps records :
  EnvFits d owner (enter snapshot) -> Permutation (localEdges d owner) ps ->
  IsolatedRuns d h (enter snapshot) ps records ->
  isolatedLocal d owner snapshot records = edgeLocal d owner h snapshot.
Proof.
  intros F P T. pose proof (sequential_isolated_equivalent d owner h valid snapshot ps records F P T) as E.
  rewrite <- (edgeLocalOrder_permutation d owner h valid snapshot ps F P).
  unfold edgeLocalOrder,isolatedLocal. unfold edgeLocalStateOrder in E.
  destruct (activateEdges d h (enter snapshot) ps) as [runs| | | |];
    cbn [next] in E |- *; try destruct (commitEdges (freshFrame (fst runs)) (snd runs));
    destruct (isolatedCommit (enter snapshot) records); cbn [next failure] in *; try congruence.
  now rewrite (projectValues_env_equiv _ _ _ E).
Qed.

Theorem edge_unwritten_lane owner h snapshot ps records after key bit :
  EnvFits d owner (enter snapshot) -> Permutation (localEdges d owner) ps ->
  IsolatedRuns d h (enter snapshot) ps records -> edgeLocalStateOrder d h snapshot ps = Done after ->
  (forall logs, aggregate (map snd records) = Done logs ->
    ~ LogTarget (replayBlocking records ++ concat logs) key bit) ->
  readLane after key bit = readLane (enter snapshot) key bit.
Proof.
  intros F P T A Untouched. pose proof (sequential_isolated_equivalent d owner h valid _ _ _ F P T) as V.
  rewrite A in V. destruct (isolatedCommit _ _) as [other| | | |] eqn:C; try discriminate.
  destruct (isolatedCommit_native _ _ _ C) as [logs [L Writes]].
  assert (Members : Forall (fun p => (exists id, In (id,p) (process_table d)) /\ process_owner p = owner) ps).
  { eapply Permutation_Forall; [exact P|]. unfold localEdges. apply Forall_map.
    eapply Forall_impl; [|exact (proj2 (local_activation_rows d owner valid))].
    intros r [R O]. split; [exact (edge_row_member d r R)|exact O]. }
  pose proof (isolated_typed _ _ _ _ _ _ _ (proj1 valid) Members T
    (activation_aggregate_inv _ _ L)) as Typed.
  transitivity (readLane other key bit).
  - unfold readLane,readLeaf. now rewrite V.
  - exact (log_lane_frame d owner _ (enter snapshot) other (proj1 valid) F Typed
      (proj2 (commit_exact _ _ _) Writes) key bit (Untouched logs L)).
Qed.

Context (external : InstanceId -> option (Result FlopsUpdate)) (orders : InstanceId -> list Process)
  (order : forall i, Permutation (localEdges d i) (orders i)).

Theorem isolatedTree_exact fuel h owner snapshot result :
  EdgeReachFits d external owner snapshot ->
  (IsolatedTree d external orders fuel h owner snapshot result <->
    result = edgeTree d external fuel h owner snapshot).
Proof.
  revert owner snapshot result. induction fuel as [|n IH]; intros owner snapshot result F;
    cbn [IsolatedTree edgeTree]; destruct (external owner) eqn:X; try reflexivity.
  destruct (entry d owner) as [occ|] eqn:E; [|reflexivity].
  assert (Here := F [] owner snapshot (EdgeHere d external owner snapshot) X).
  let Child := constr:(fun j =>
    take sub <- fetch (child snapshot j);
    take u <- edgeTree d external n h j sub; Done (j,u)) in
  assert (Children : forall rs, Forall2 (fun j r => match child snapshot j with
      | None => r = Missing
      | Some sub => exists u, IsolatedTree d external orders n h j sub u /\ r = attach j u
      end) (selected_children occ) rs <-> rs = map Child (selected_children occ)).
  { intro rs. apply forall2_graph. intros j J r. destruct (child snapshot j) as [sub|] eqn:C;
      cbn [next fetch]; [|reflexivity].
    assert (Sub : EdgeReachFits d external j sub).
    { intros path k m R Open. eapply F; [eapply EdgeBelow; eassumption|exact Open]. }
    split.
    - intros [u [T ->]]. apply (IH _ _ _ Sub) in T. now subst u.
    - intro Eq. exists (edgeTree d external n h j sub). split; [apply (IH _ _ _ Sub); reflexivity|exact Eq]. }
  split.
  - intros [records [rs [T [R ->]]]]. apply Children in R. subst rs.
    rewrite (isolatedLocal_exact owner h snapshot _ _ Here (order owner) T). reflexivity.
  - intro Eq. destruct (isolated_runs_total d h (enter snapshot) (orders owner)) as [records T].
    exists records. eexists. split; [exact T|]. split; [apply Children; reflexivity|].
    rewrite (isolatedLocal_exact owner h snapshot _ _ Here (order owner) T). exact Eq.
Qed.

Theorem EdgePhase_isolated_exact h ports settled result :
  EdgeReachFits d external (rootInstance d) settled ->
  (IsolatedEdgePhase d external orders h ports settled result <->
    result = EdgePhase d external h ports settled).
Proof.
  intro F. unfold IsolatedEdgePhase,EdgePhase. destruct (external (rootInstance d)); [reflexivity|].
  split.
  - intros [u [T ->]]. apply (isolatedTree_exact _ _ _ _ _ F) in T. now subst u.
  - intro E. eexists. split; [apply (isolatedTree_exact _ _ _ _ _ F); reflexivity|exact E].
Qed.

Theorem EdgePhase_permutation h ports settled :
  EdgeReachFits d external (rootInstance d) settled ->
  EdgePhaseOrder d external orders h ports settled = EdgePhase d external h ports settled.
Proof. exact (EdgePhaseOrder_permutation d (fun i n => edgeLocalOrder_permutation d i n valid)
  external orders h ports settled order). Qed.

Corollary EdgePhase_TreeFitsEtrs_permutation etrs h ports settled :
  (forall i, external i = None -> etrs i = None) -> TreeFitsEtrs d etrs (rootInstance d) settled ->
  EdgePhaseOrder d external orders h ports settled = EdgePhase d external h ports settled.
Proof. intros M T. apply EdgePhase_permutation. eapply TreeFitsEtrs_EdgeReachFits; eassumption. Qed.

Corollary EdgePhase_trsT_permutation h ports settled old :
  EdgeReachFits d external (rootInstance d) settled ->
  (take r <- EdgePhaseOrder d external orders h ports settled; Done (trsT old (fst r),snd r)) =
  (take r <- EdgePhase d external h ports settled; Done (trsT old (fst r),snd r)).
Proof. intro F. now rewrite EdgePhase_permutation. Qed.
End Correctness.

(* Only the callee can validate a patch in its own opaque ID space. No
   assumptions about patches are needed on inline nodes or failed imports. *)
Section Patch.
Context (d : TypedDesign) (etrs : EtrsState) (external : InstanceId -> option (Result FlopsUpdate))
  (mask : forall i, external i = None -> etrs i = None)
  (opaque : forall i u, external i = Some (Done u) ->
    exists b, etrs i = Some b /\ boundary_patch b u).

Lemma install_updates owner occ here updates :
  etrs owner = None -> entry d owner = Some occ ->
  EnvFits d owner (enter here) -> KeysWithin (FlopsKey d owner) here ->
  (forall j, child here j = None) ->
  (forall j u, In (j,u) updates -> In j (selected_children occ) /\ UpdateFits d etrs j u) ->
  UpdateFits d etrs owner (fold_right (fun pair tree => install tree (fst pair) (snd pair)) here updates).
Proof.
  intros Open E F K Empty Good. apply UpdateInline; [exact Open| | |].
  - unfold enter. clear Good. induction updates; cbn [fold_right]; [exact F|].
    now rewrite variables_install.
  - unfold KeysWithin. clear Good. induction updates; cbn [fold_right]; [exact K|].
    now rewrite variables_install.
  - intros j t C. assert (I : In (j,t) updates).
    { clear Good. induction updates as [|[k u] rest IH]; cbn [fold_right fst snd] in C.
      - rewrite Empty in C. discriminate.
      - destruct (instance_id_eq_dec k j) as [->|N].
        + rewrite child_install in C. injection C as ->. now left.
        + rewrite sibling in C by exact N. right. now apply IH. }
    destruct (Good j t I) as [M T]. split; [now exists occ|exact T].
Qed.

Lemma edgeTree_update_fits fuel h owner snapshot u :
  edgeTree d external fuel h owner snapshot = Done u -> UpdateFits d etrs owner u.
Proof.
  revert owner snapshot u. induction fuel as [|n IH]; intros owner snapshot u;
    cbn [edgeTree]; destruct (external owner) as [r|] eqn:X; try discriminate.
  1,2: intros ->; destruct (opaque _ _ X) as [b [B U]]; now apply (UpdateOpaque _ _ _ _ b).
  destruct (entry d owner) as [occ|] eqn:E; [|discriminate].
  destruct (aggregate _) as [updates| | | |] eqn:A; cbn [next]; try discriminate.
  apply activation_aggregate_inv in A. destruct updates as [|[k here] rest]; [discriminate|].
  cbn [map] in A. injection A as Local Children. intro U. injection U as <-.
  destruct (edgeLocal d owner h snapshot) as [v| | | |] eqn:L; cbn [next] in Local; try discriminate.
  injection Local as <- <-. destruct (edgeLocal_valid _ _ _ _ _ L) as [F K].
  eapply install_updates; [apply mask; exact X|exact E|exact F|exact K| |].
  - intro j. unfold edgeLocal in L. destruct (activateEdges _ _ _ _) as [runs| | | |];
      cbn [next] in L; try discriminate.
    destruct (commitEdges _ _) as [a| | | |]; cbn [next] in L; try discriminate.
    destruct (localCheck _ _ _ _); try discriminate. injection L as <-. apply PositiveMap.gempty.
  - intros j t I. apply (in_map (@Done (InstanceId * FlopsUpdate))) in I.
    rewrite <- Children in I. apply in_map_iff in I. destruct I as [i [R M]].
    destruct (child snapshot i) as [sub|]; cbn [fetch next] in R; try discriminate.
    destruct (edgeTree d external n h i sub) eqn:Run; cbn [next] in R; try discriminate.
    injection R as <- <-. split; [exact M|eapply IH; exact Run].
Qed.

Theorem EdgePhase_update_fits h ports settled u o :
  EdgePhase d external h ports settled = Done (u,o) -> UpdateFits d etrs (rootInstance d) u.
Proof.
  unfold EdgePhase. destruct (external (rootInstance d)); [discriminate|].
  destruct (edgeTree _ _ _ _ _ _) eqn:T, (extractOutputs _ _); cbn; try discriminate.
  injection 1 as <- <-. eapply edgeTree_update_fits; exact T.
Qed.
End Patch.
