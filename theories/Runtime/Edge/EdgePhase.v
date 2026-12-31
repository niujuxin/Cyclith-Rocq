From Stdlib Require Import List Bool NArith FMapPositive Sorting.Permutation.
Require Export Cyclith.Runtime.Core.Initial.
Require Import Cyclith.Runtime.Edge.EdgePhaseBase.
Require Import Cyclith.Activation.Masked.Statement.
Require Import Cyclith.Runtime.Core.Result.
Require Import Cyclith.Runtime.Core.PatchFits.
Require Import Cyclith.Runtime.Edge.Canonical.
Require Import Cyclith.Runtime.Trace.Footprints.
Import ListNotations.

(* Absent mask entries retain their full-known meaning; absent data is never
   allocated by entry into an instance. *)
Definition partialEnter (m : PartialHMap) : PartialEnv :=
  mkPartialEnv (enter (treeData m))
    (PositiveMap.mapi (fun _ v => linearValue v) (variables (treeMasks m)))
    (PositiveMap.empty N).

Definition partialChild (m : PartialHMap) j : Result PartialHMap :=
  take data <- fetch (child (treeData m) j);
  Done (mkPartialHMap data
    (match child (treeMasks m) j with Some masks => masks | None => emptyTree end)).

Definition EdgeEffect := (Writes * Writes)%type.
Definition isolatedEdge d height snapshot p : Result EdgeEffect :=
  take run <- activateFootprintChecked d height p snapshot;
  Done (snd (fst run), snd run).

(* Footprints are actual effects, not MayWrite. Replaying against empty
   storage allocates unknown siblings and records precisely the assigned
   lanes. Combining the two phases here permits source-order overwrites
   within a process while rejecting overlap between different processes. *)
Definition effectFootprint d (effect : EdgeEffect) : Result PartialEnv :=
  commitWrites d (mkPartialEnv emptyEnv (PositiveMap.empty N)
    (PositiveMap.empty N)) (fst effect ++ snd effect).
Definition footprintsApart a b :=
  forallb (fun kv =>
    N.eqb (N.land (maskAt a (InstanceSlot (symbolOfKey (fst kv))))
      (maskAt b (InstanceSlot (symbolOfKey (fst kv))))) 0%N)
    (PositiveMap.elements (own (partialData a))).
Fixpoint allPairsApart (fs : list PartialEnv) : bool :=
  match fs with
  | [] => true
  | f :: rest => forallb (footprintsApart f) rest && allPairsApart rest
  end.
Fixpoint doneFootprints (rs : list (Result PartialEnv)) : list PartialEnv :=
  match rs with
  | [] => []
  | Done f :: rest => f :: doneFootprints rest
  | _ :: rest => doneFootprints rest
  end.
Definition effectsDisjoint d (effects : list EdgeEffect) : Result unit :=
  let fps := map (effectFootprint d) effects in
  let pairCheck : Result unit :=
    if allPairsApart (doneFootprints fps) then Done tt else Invalid in
  match joinFailure (failure (aggregate fps)) (failure pairCheck) with
  | Some e => raiseError e
  | None => Done tt
  end.

Fixpoint replayBlocking d current (effects : list EdgeEffect) :=
  match effects with
  | [] => Done current
  | effect :: rest => take after <- commitWrites d current (fst effect);
      replayBlocking d after rest
  end.
Fixpoint replayNBA d current (effects : list EdgeEffect) :=
  match effects with
  | [] => Done current
  | effect :: rest => take after <- commitWrites d current (snd effect);
      replayNBA d after rest
  end.
Definition replayEffects d snapshot supplied :=
  let effects := canonicalEdgeEffects supplied in
  take ignored <- effectsDisjoint d effects;
  take blocked <- replayBlocking d snapshot effects;
  replayNBA d (freshPartial blocked) effects.

(* A key whose persistent lanes remain unknown cannot be encoded as a
   canonical two-state patch. Fail Missing rather than silently inventing
   persistent zeroes. Missing keys remain absent. *)
Fixpoint projectPersistentRows d owner (after : PartialEnv)
    (rows : list (positive * Value)) : Result ValueMap :=
  match rows with
  | [] => Done (PositiveMap.empty Value)
  | (k,v) :: rest =>
      take tail <- projectPersistentRows d owner after rest;
      let s := symbolOfKey k in
      if maskedFlopsKeyb d owner s then
        let required := persistentMask d owner s in
        if N.eqb (N.land (maskAt after (InstanceSlot s)) required) required then
          Done (PositiveMap.add k (canonicalize d owner s v) tail)
        else Missing
      else Done tail
  end.
Definition projectPersistent d owner after : Result FlopsUpdate :=
  take vs <- projectPersistentRows d owner after
    (PositiveMap.elements (own (partialData after)));
  let update := Node vs (PositiveMap.empty HMap) in
  if localCanonicalCheck d owner update then Done update else Invalid.

Definition edgeLocalWith d owner height snapshot ps : Result FlopsUpdate :=
  let initial := partialEnter snapshot in
  take effects <- aggregate (map (isolatedEdge d height initial) ps);
  take after <- replayEffects d initial effects;
  projectPersistent d owner after.
Definition edgeLocal d owner height snapshot :=
  edgeLocalWith d owner height snapshot (localEdges d owner).

Fixpoint edgeTree d (external : InstanceId -> option (Result FlopsUpdate))
    fuel height owner (settled : PartialHMap) : Result FlopsUpdate :=
  match external owner with
  | Some update => update
  | None => match fuel with
    | O => Invalid
    | S n => match entry d owner with
      | None => Invalid
      | Some occurrence =>
          let here := edgeLocal d owner height settled in
          let below := map (fun j =>
            take snapshot <- partialChild settled j;
            take update <- edgeTree d external n height j snapshot;
            Done (j,update)) (selected_children occurrence) in
          take updates <- aggregate ((take u <- here; Done (owner,u)) :: below);
          match updates with
          | [] => Invalid
          | (_,hereUpdate) :: children => Done (fold_right
              (fun pair tree => install tree (fst pair) (snd pair)) hereUpdate children)
          end
      end
    end
  end.

Definition extractPartialOutputs ports settled :=
  extractOutputs ports (Node (own (fullProjection (partialEnter settled)))
    (PositiveMap.empty HMap)).
Definition EdgePhase d external height ports (settled : PartialHMap)
    : Result (FlopsUpdate * OutputsState) :=
  match external (rootInstance d) with
  | Some _ => Invalid
  | None =>
    let update := edgeTree d external (List.length (instance_table d)) height
      (rootInstance d) settled in
    let outputs := extractPartialOutputs ports settled in
    take both <- aggregate [update; outputs];
    match both with [u;o] => Done (u,o) | _ => Invalid end
  end.

Theorem EdgePhase_root_external d external height ports settled update :
  external (rootInstance d) = Some update ->
  EdgePhase d external height ports settled = Invalid.
Proof. intro H. unfold EdgePhase. now rewrite H. Qed.

Theorem projectPersistent_checked d owner after update :
  projectPersistent d owner after = Done update ->
  localCanonicalCheck d owner update = true.
Proof.
  unfold projectPersistent.
  destruct (projectPersistentRows d owner after
    (PositiveMap.elements (own (partialData after)))); cbn; try discriminate.
  destruct (localCanonicalCheck d owner (Node v (PositiveMap.empty HMap))) eqn:C;
    try discriminate. now injection 1 as <-.
Qed.

Theorem projectPersistent_canonical d owner after update :
  projectPersistent d owner after = Done update -> LocalFlops d owner update.
Proof. intro H. apply localCanonicalCheck_sound. now apply projectPersistent_checked in H. Qed.

(* Reuse the unchanged, layout-independent sparse patch preservation core;
   opaque children retain their supplied boundary contract. *)
Theorem edgePatch_preserves d etrs owner old update :
  FlopsFit d etrs owner old -> UpdateFits d etrs owner update ->
  FlopsFit d etrs owner (trsT old update).
Proof. apply trsT_flops_fit. Qed.

Theorem isolatedEdge_snapshot_permutation d height snapshot ps qs :
  Permutation ps qs ->
  Permutation (map (isolatedEdge d height snapshot) ps)
    (map (isolatedEdge d height snapshot) qs).
Proof. apply Permutation_map. Qed.

(* Source order is retained inside each log, including overlapping NBAs. *)
Lemma commitWrites_append d e xs ys :
  commitWrites d e (xs ++ ys) =
    (take mid <- commitWrites d e xs; commitWrites d mid ys).
Proof.
  revert e. induction xs as [|[a v] rest IH]; intro e; cbn; [reflexivity|].
  destruct (store d e a v); cbn; auto.
Qed.

Lemma replayBlocking_concat d e effects :
  replayBlocking d e effects =
    commitWrites d e (concat (map fst effects)).
Proof.
  revert e. induction effects as [|effect rest IH]; intro e; cbn; [reflexivity|].
  rewrite commitWrites_append.
  destruct (commitWrites d e (fst effect)); cbn; auto.
Qed.

Lemma replayNBA_concat d e effects :
  replayNBA d e effects = commitWrites d e (concat (map snd effects)).
Proof.
  revert e. induction effects as [|effect rest IH]; intro e; cbn; [reflexivity|].
  rewrite commitWrites_append.
  destruct (commitWrites d e (snd effect)); cbn; auto.
Qed.

Theorem edgeTree_opaque d external fuel height owner settled update :
  external owner = Some update ->
  edgeTree d external fuel height owner settled = update.
Proof. destruct fuel; cbn [edgeTree]; intro H; now rewrite H. Qed.

Theorem isolatedEdge_failure_permutation d height snapshot ps qs :
  Permutation ps qs ->
  failure (aggregate (map (isolatedEdge d height snapshot) ps)) =
  failure (aggregate (map (isolatedEdge d height snapshot) qs)).
Proof. intro H. apply aggregate_error_permutation. now apply Permutation_map. Qed.

Theorem EdgePhase_outputs_settled d external height ports settled u o :
  EdgePhase d external height ports settled = Done (u,o) ->
  extractPartialOutputs ports settled = Done o.
Proof.
  unfold EdgePhase. destruct (external (rootInstance d)); [discriminate|].
  destruct (edgeTree d external (List.length (instance_table d)) height
    (rootInstance d) settled), (extractPartialOutputs ports settled);
    cbn; try discriminate. now injection 1 as <- <-.
Qed.

Theorem replayEffects_permutation d snapshot es fs :
  Permutation es fs -> replayEffects d snapshot es = replayEffects d snapshot fs.
Proof. intro P. unfold replayEffects. now rewrite (canonicalEdgeEffects_perm _ _ P). Qed.

Theorem replayedUpdate_permutation d owner snapshot es fs :
  Permutation es fs ->
  (take after <- replayEffects d snapshot es; projectPersistent d owner after) =
  (take after <- replayEffects d snapshot fs; projectPersistent d owner after).
Proof. intro P. now rewrite (replayEffects_permutation d snapshot es fs P). Qed.
