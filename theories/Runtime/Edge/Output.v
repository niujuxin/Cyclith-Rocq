From Stdlib Require Import List Bool NArith FMapPositive FMapFacts Sorting.Permutation.
Require Import Cyclith.Runtime.Edge.EdgePhase.
Require Import Cyclith.Runtime.Edge.EdgePhaseBase.
Require Import Cyclith.Runtime.Edge.Preservation.
Require Import Cyclith.Activation.Masked.Storage.
Require Import Cyclith.Runtime.Core.Result.
Import ListNotations.
Module OutputMapFacts := WProperties_fun PositiveMap.E PositiveMap.

Definition outputKnown ms k v :=
  N.eqb (N.land (match PositiveMap.find k ms with Some m => m | None => fullMask v end)
    (fullMask v)) (fullMask v).

Lemma projectMap_find vs ms k :
  PositiveMap.find k (projectMap vs ms) =
  match PositiveMap.find k vs with
  | Some v => if outputKnown ms k v then Some v else None
  | None => None end.
Proof.
  unfold projectMap.
  apply (OutputMapFacts.fold_rec
    (P :=
    (fun source acc => forall k, PositiveMap.find k acc =
      match PositiveMap.find k source with
      | Some v => if outputKnown ms k v then Some v else None | None => None end))).
  - intros m Empty key. rewrite PositiveMap.gempty.
    destruct (PositiveMap.find key m) eqn:E; [|reflexivity].
    exfalso. exact (Empty key v E).
  - intros key v acc before after Member Absent Add IH target.
    change (PositiveMap.find target
      (if outputKnown ms key v then PositiveMap.add key v acc else acc) =
      match PositiveMap.find target after with
      | Some w => if outputKnown ms target w then Some w else None | None => None end).
    rewrite (Add target).
    destruct (Pos.eq_dec key target) as [->|D].
    + rewrite PositiveMap.gss.
      destruct (outputKnown ms target v); [apply PositiveMap.gss|].
      rewrite IH. destruct (PositiveMap.find target before) eqn:E; [|reflexivity].
      exfalso. apply Absent. exists v0. exact E.
    + rewrite PositiveMap.gso by congruence.
      destruct (outputKnown ms key v); [rewrite PositiveMap.gso by congruence|]; apply IH.
Qed.

Theorem fullProjection_lookup e k v :
  lookup (fullProjection e) k = Some v <->
  lookup (partialData e) k = Some v /\
  N.land (maskAt e k) (fullMask v) = fullMask v.
Proof.
  destruct k as [s|s]; unfold fullProjection, lookup; cbn [own locals].
  all: rewrite projectMap_find; unfold outputKnown, maskAt, maskEntry;
    cbn [lookup]; destruct (PositiveMap.find (symbolKey s) _) eqn:E;
    [|split; [discriminate|intros [H _]; discriminate]].
  all: destruct (N.eqb _ _) eqn:K; split; intros H; try discriminate.
  all: try (injection H as <-; split; [reflexivity|now apply N.eqb_eq in K]).
  all: destruct H as [[= <-] H]; try reflexivity;
    apply N.eqb_neq in K; contradiction.
Qed.

Theorem extractPartialOutputs_complete ports settled out :
  extractPartialOutputs ports settled = Done out ->
  exists values, Forall2 (fun p v =>
    lookup (partialData (partialEnter settled)) (InstanceSlot (port_desc_symbol p)) = Some v /\
    N.land (maskAt (partialEnter settled) (InstanceSlot (port_desc_symbol p)))
      (fullMask v) = fullMask v /\
    conforms (port_desc_layout p) v = true) ports values /\
    out = assembleOutputs ports values.
Proof.
  unfold extractPartialOutputs, extractOutputs.
  destruct (aggregate _) as [values| | | |] eqn:A; cbn; try discriminate.
  intros [= <-]. exists values. split; [|reflexivity].
  apply aggregate_inv in A.
  revert values A. induction ports as [|p ports IH]; intros values A.
  - destruct values; [constructor|discriminate].
  - destruct values as [|v values]; [discriminate|].
    cbn in A. injection A as H T. constructor; [|now apply IH].
    unfold extractOutput in H. cbn [variables] in H.
    destruct (PositiveMap.find _ _) as [data|] eqn:D; cbn in H; try discriminate.
    unfold checked in H. destruct (conforms _ data) eqn:C; try discriminate.
    injection H as <-.
    assert (lookup (fullProjection (partialEnter settled))
      (InstanceSlot (port_desc_symbol p)) = Some data) as L by exact D.
    apply fullProjection_lookup in L as [L K]. auto.
Qed.

Theorem EdgePhase_outputs_complete d external height ports settled update out :
  EdgePhase d external height ports settled = Done (update,out) ->
  exists values, Forall2 (fun p v =>
    lookup (partialData (partialEnter settled)) (InstanceSlot (port_desc_symbol p)) = Some v /\
    N.land (maskAt (partialEnter settled) (InstanceSlot (port_desc_symbol p)))
      (fullMask v) = fullMask v /\ conforms (port_desc_layout p) v = true) ports values /\
    out = assembleOutputs ports values.
Proof. intro H. apply extractPartialOutputs_complete. eapply EdgePhase_outputs_settled; exact H. Qed.

Lemma aggregateOutput_permutation {A} (rs ss : list (Result A)) xs ys :
  Permutation rs ss -> aggregate rs = Done xs -> aggregate ss = Done ys ->
  Permutation xs ys.
Proof.
  intros P R S. apply aggregate_inv in R,S. rewrite R,S in P.
  assert (Unwrap : forall zs : list A,
    flat_map (fun r : Result A => match r with Done x => [x] | _ => [] end)
      (map Done zs) = zs).
  { intro zs. induction zs; cbn; congruence. }
  pose proof (Permutation_flat_map (fun r : Result A =>
    match r with Done x => [x] | _ => [] end) P) as Q.
  now rewrite !Unwrap in Q.
Qed.

Theorem edgeLocalWith_result_permutation d owner height snapshot ps qs :
  Permutation ps qs ->
  edgeLocalWith d owner height snapshot ps = edgeLocalWith d owner height snapshot qs.
Proof.
  intro P.
  pose proof (isolatedEdge_snapshot_permutation d height (partialEnter snapshot) ps qs P) as Q.
  pose proof (aggregate_error_permutation _ _ Q) as Fail.
  unfold edgeLocalWith.
  destruct (aggregate (map (isolatedEdge d height (partialEnter snapshot)) ps))
    as [es| | | |] eqn:E;
  destruct (aggregate (map (isolatedEdge d height (partialEnter snapshot)) qs))
    as [fs| | | |] eqn:F; cbn [failure next] in Fail |- *;
    try discriminate; try reflexivity.
  pose proof (aggregateOutput_permutation _ _ _ _ Q E F) as R.
  now rewrite (replayEffects_permutation d (partialEnter snapshot) es fs R).
Qed.
