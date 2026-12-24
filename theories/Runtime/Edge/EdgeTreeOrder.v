From Stdlib Require Import List Sorting.Permutation.
Require Export Cyclith.Runtime.Edge.EdgePhase.
Require Import Cyclith.Check.Drivers.
Import ListNotations.

(* This is the native local evaluator, with only its enumeration exposed. *)
Definition edgeLocalOrder d owner height snapshot (ps : list Process)
    : Result FlopsUpdate :=
  take runs <- activateEdges d height (enter snapshot) ps;
  take after <- commitEdges (freshFrame (fst runs)) (snd runs);
  let update := projectValues (flopsKeyb d owner) after in
  if localCheck d owner (flopsKeyb d owner) update then Done update else Invalid.

Theorem edgeLocalOrder_canonical d owner height snapshot :
  edgeLocalOrder d owner height snapshot (localEdges d owner) =
    edgeLocal d owner height snapshot.
Proof. reflexivity. Qed.

Definition localEdgeRows d owner := filter
  (fun row => sameInstance owner (process_owner (snd row))) (edgeRows d).

Lemma keys_filter {I A} (f : I * A -> bool) rows :
  NoDup (map fst rows) -> NoDup (map fst (filter f rows)).
Proof.
  induction rows as [|[k v] rows IH]; cbn; intro N; [constructor|].
  inversion N as [|? ? H T]; subst. destruct (f (k,v)); cbn.
  - constructor; [|now apply IH]. intro K. apply H.
    apply in_map_iff in K as [row [E K]]. apply filter_In in K as [K _].
    apply in_map_iff. exists row. auto.
  - now apply IH.
Qed.

Theorem localEdgeRows_keys d owner :
  NoDup (map fst (process_table d)) ->
  NoDup (map fst (localEdgeRows d owner)).
Proof. intro N. apply keys_filter. unfold edgeRows. now apply keys_filter. Qed.

Theorem localEdgeRows_members d owner :
  Forall (fun row => In row (edgeRows d) /\
    sameInstance owner (process_owner (snd row)) = true)
    (localEdgeRows d owner).
Proof.
  apply Forall_forall. intros row R. now apply filter_In in R.
Qed.

(* Row identities are retained even if distinct rows have equal processes. *)
Theorem localEdges_permutation_rows d owner ps :
  Permutation (localEdges d owner) ps ->
  exists rows, ps = map snd rows /\
    Permutation (localEdgeRows d owner) rows /\
    Forall (fun row => In row (edgeRows d) /\
      sameInstance owner (process_owner (snd row)) = true) rows /\
    (NoDup (map fst (process_table d)) -> NoDup (map fst rows)).
Proof.
  intro P. apply Permutation_sym in P.
  destruct (Permutation_map_inv snd (localEdgeRows d owner) P)
    as [rows [E R]]. exists rows. split; [exact E|]. split; [exact R|].
  split.
  - eapply Permutation_Forall; [exact R|apply localEdgeRows_members].
  - intro N. eapply Permutation_NoDup.
    + apply Permutation_map. exact R.
    + now apply localEdgeRows_keys.
Qed.

Fixpoint edgeTreeOrder d (external : InstanceId -> option (Result FlopsUpdate))
    (orders : InstanceId -> list Process) fuel height owner (settled : HMap)
    : Result FlopsUpdate :=
  match external owner with
  | Some update => update
  | None => match fuel with
    | O => Invalid
    | S n => match entry d owner with
      | None => Invalid
      | Some occurrence =>
          let hereResult := edgeLocalOrder d owner height settled (orders owner) in
          let children := map (fun j =>
            take snapshot <- fetch (child settled j);
            take update <- edgeTreeOrder d external orders n height j snapshot;
            Done (j, update)) (selected_children occurrence) in
          take updates <- aggregate ((take u <- hereResult; Done (owner,u)) :: children);
          match updates with
          | [] => Invalid
          | (_,here) :: below => Done (fold_right
              (fun pair tree => install tree (fst pair) (snd pair)) here below)
          end
      end
    end
  end.

Definition EdgePhaseOrder d external orders height ports (settled : HMap)
    : Result (FlopsUpdate * OutputsState) :=
  match external (rootInstance d) with
  | Some _ => Invalid
  | None =>
    let update := edgeTreeOrder d external orders (length (instance_table d))
      height (rootInstance d) settled in
    let outputs := extractOutputs ports settled in
    take both <- aggregate [update; outputs];
    match both with [u;o] => Done (u,o) | _ => Invalid end
  end.

Theorem edgeTreeOrder_canonical d external fuel height owner settled :
  edgeTreeOrder d external (localEdges d) fuel height owner settled =
    edgeTree d external fuel height owner settled.
Proof.
  revert owner settled. induction fuel as [|n IH]; intros owner settled;
    cbn [edgeTreeOrder edgeTree]; destruct (external owner); try reflexivity.
  destruct (entry d owner) as [occurrence|]; [|reflexivity].
  rewrite edgeLocalOrder_canonical.
  assert (E : map (fun j =>
    take snapshot <- fetch (child settled j);
    take update <- edgeTreeOrder d external (localEdges d) n height j snapshot;
    Done (j,update)) (selected_children occurrence) =
    map (fun j =>
    take snapshot <- fetch (child settled j);
    take update <- edgeTree d external n height j snapshot;
    Done (j,update)) (selected_children occurrence)).
  { apply map_ext. intro j. destruct (child settled j); cbn [fetch next]; auto.
    now rewrite IH. }
  now rewrite E.
Qed.

Theorem EdgePhaseOrder_canonical d external height ports settled :
  EdgePhaseOrder d external (localEdges d) height ports settled =
    EdgePhase d external height ports settled.
Proof.
  unfold EdgePhaseOrder, EdgePhase. destruct (external (rootInstance d)); auto.
  now rewrite edgeTreeOrder_canonical.
Qed.

(* Paths record precisely native traversal: an opaque parent is never crossed.
   Missing snapshots and missing declarations cause errors, not fit obligations. *)
Inductive EdgeReach d (external : InstanceId -> option (Result FlopsUpdate)) :
    InstanceId -> HMap -> list InstanceId -> InstanceId -> HMap -> Prop :=
| EdgeHere : forall i m, EdgeReach d external i m [] i m
| EdgeBelow : forall i m e j t path owner subtree,
    external i = None -> entry d i = Some e ->
    In j (selected_children e) -> child m j = Some t ->
    EdgeReach d external j t path owner subtree ->
    EdgeReach d external i m (j :: path) owner subtree.

Definition EdgeReachFits d external i m :=
  forall path owner subtree, EdgeReach d external i m path owner subtree ->
    external owner = None -> EnvFits d owner (enter subtree).

Theorem TreeFitsEtrs_EdgeReachFits d etrs external i m :
  (forall owner, external owner = None -> etrs owner = None) ->
  TreeFitsEtrs d etrs i m -> EdgeReachFits d external i m.
Proof.
  intros Mask Fits path owner subtree Reach. revert Fits.
  induction Reach as [i m|i m e j t path owner subtree X E J C R IH];
    intros Fits Open.
  - inversion Fits; subst; [rewrite (Mask _ Open) in *; discriminate|assumption].
  - inversion Fits; subst.
    + rewrite (Mask _ X) in *. discriminate.
    + apply IH; [eauto|exact Open].
Qed.

Section Permutations.
  Variable d : TypedDesign.
  Context (local_order : forall owner height snapshot ps,
    EnvFits d owner (enter snapshot) ->
    Permutation (localEdges d owner) ps ->
    edgeLocalOrder d owner height snapshot ps = edgeLocal d owner height snapshot).

  Theorem edgeTreeOrder_permutation external orders fuel height owner settled :
    (forall i, Permutation (localEdges d i) (orders i)) ->
    EdgeReachFits d external owner settled ->
    edgeTreeOrder d external orders fuel height owner settled =
      edgeTree d external fuel height owner settled.
  Proof.
    intro P. revert owner settled. induction fuel as [|n IH]; intros owner settled Fits;
      cbn [edgeTreeOrder edgeTree]; destruct (external owner) eqn:X; try reflexivity.
    destruct (entry d owner) as [occurrence|] eqn:E; [|reflexivity].
    rewrite (local_order owner height settled (orders owner)
      (Fits [] owner settled (EdgeHere d external owner settled) X) (P owner)).
    assert (Children : map (fun j =>
      take snapshot <- fetch (child settled j);
      take update <- edgeTreeOrder d external orders n height j snapshot;
      Done (j,update)) (selected_children occurrence) =
      map (fun j =>
      take snapshot <- fetch (child settled j);
      take update <- edgeTree d external n height j snapshot;
      Done (j,update)) (selected_children occurrence)).
    { apply map_ext_in. intros j J. destruct (child settled j) as [t|] eqn:C;
        cbn [fetch next]; [|reflexivity].
      rewrite IH; [reflexivity|].
      intros path k subtree R Open. eapply Fits; [|exact Open].
      eapply EdgeBelow; eauto. }
    now rewrite Children.
  Qed.

  Theorem EdgePhaseOrder_permutation external orders height ports settled :
    (forall i, Permutation (localEdges d i) (orders i)) ->
    EdgeReachFits d external (rootInstance d) settled ->
    EdgePhaseOrder d external orders height ports settled =
      EdgePhase d external height ports settled.
  Proof.
    intros P Fits. unfold EdgePhaseOrder, EdgePhase.
    destruct (external (rootInstance d)); [reflexivity|].
    now rewrite edgeTreeOrder_permutation.
  Qed.

  Corollary EdgePhaseOrder_TreeFitsEtrs external orders etrs height ports settled :
    (forall i, Permutation (localEdges d i) (orders i)) ->
    (forall owner, external owner = None -> etrs owner = None) ->
    TreeFitsEtrs d etrs (rootInstance d) settled ->
    EdgePhaseOrder d external orders height ports settled =
      EdgePhase d external height ports settled.
  Proof.
    intros P Mask Fits. apply EdgePhaseOrder_permutation; [exact P|].
    eapply TreeFitsEtrs_EdgeReachFits; eassumption.
  Qed.

  Corollary EdgePhaseOrder_orders_equal external orders orders' height ports settled :
    (forall i, Permutation (localEdges d i) (orders i)) ->
    (forall i, Permutation (localEdges d i) (orders' i)) ->
    EdgeReachFits d external (rootInstance d) settled ->
    EdgePhaseOrder d external orders height ports settled =
      EdgePhaseOrder d external orders' height ports settled.
  Proof.
    intros P Q Fits. rewrite !EdgePhaseOrder_permutation; auto.
  Qed.

  Corollary EdgePhaseOrder_failure_permutation external orders height ports settled :
    (forall i, Permutation (localEdges d i) (orders i)) ->
    EdgeReachFits d external (rootInstance d) settled ->
    failure (EdgePhaseOrder d external orders height ports settled) =
      failure (EdgePhase d external height ports settled).
  Proof. intros P Fits. now rewrite EdgePhaseOrder_permutation. Qed.

  Corollary edgeTreeOrder_trsT_permutation external orders fuel height owner settled old :
    (forall i, Permutation (localEdges d i) (orders i)) ->
    EdgeReachFits d external owner settled ->
    (take update <- edgeTreeOrder d external orders fuel height owner settled;
      Done (trsT old update)) =
    (take update <- edgeTree d external fuel height owner settled;
      Done (trsT old update)).
  Proof. intros P Fits. now rewrite edgeTreeOrder_permutation. Qed.

  Corollary EdgePhaseOrder_trsT_permutation external orders height ports settled old :
    (forall i, Permutation (localEdges d i) (orders i)) ->
    EdgeReachFits d external (rootInstance d) settled ->
    (take result <- EdgePhaseOrder d external orders height ports settled;
      Done (trsT old (fst result), snd result)) =
    (take result <- EdgePhase d external height ports settled;
      Done (trsT old (fst result), snd result)).
  Proof. intros P Fits. now rewrite EdgePhaseOrder_permutation. Qed.
End Permutations.

Theorem edgeTreeOrder_external d external orders fuel height owner settled update :
  external owner = Some update ->
  edgeTreeOrder d external orders fuel height owner settled = update.
Proof. intro X. destruct fuel; cbn [edgeTreeOrder]; now rewrite X. Qed.

Theorem EdgePhaseOrder_root_external d external orders height ports settled update :
  external (rootInstance d) = Some update ->
  EdgePhaseOrder d external orders height ports settled = Invalid.
Proof. intro X. unfold EdgePhaseOrder. now rewrite X. Qed.

(* Output uniqueness does not need a fit or permutation assumption. *)
Theorem EdgePhaseOrder_outputs_settled d external orders height ports settled u o :
  EdgePhaseOrder d external orders height ports settled = Done (u,o) ->
  extractOutputs ports settled = Done o.
Proof.
  unfold EdgePhaseOrder. destruct (external (rootInstance d)); [discriminate|].
  destruct (edgeTreeOrder d external orders (length (instance_table d))
    height (rootInstance d) settled), (extractOutputs ports settled);
    cbn; try discriminate. now injection 1 as <- <-.
Qed.

Theorem EdgePhaseOrder_success_outputs_unique d external orders orders'
    height ports settled u v o1 o2 :
  EdgePhaseOrder d external orders height ports settled = Done (u,o1) ->
  EdgePhaseOrder d external orders' height ports settled = Done (v,o2) -> o1 = o2.
Proof.
  intros A B. apply EdgePhaseOrder_outputs_settled in A.
  apply EdgePhaseOrder_outputs_settled in B. congruence.
Qed.
