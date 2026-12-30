From Stdlib Require Import List Bool FMapPositive Sorting.Permutation Lia.
Require Export Cyclith.Runtime.Comb.Publication.
Require Import Cyclith.Activation.Masked.Activation.
Require Import Cyclith.Activation.Exec.Prepare.
Require Import Cyclith.Check.Clock.
Require Export Cyclith.Runtime.Comb.Settling.
Require Export Cyclith.Runtime.Comb.ExternalComb.
Require Import Cyclith.Runtime.Trace.Footprints.
Import ListNotations.

Definition captureOutput d parent height env binding value :=
  match binding with
  | OutputValue target ctx =>
      take a <- resolveTarget d parent height env target;
      take v <- runOutput d value ctx;
      take ignored <- store d env a v; Done (Some (a,v))
  | OpenOutput _ => Done None
  | _ => Invalid end.
Definition maskedExternalInput d parent child height env e supplied row :=
  let p := snd row in
  take q <- require (namedPort supplied (port_name p));
  take binding <- require (bindingFor e (fst row));
  take v <- match binding with
    | InputValue x => runExpr d parent height env x
    | InputDefault x => runExpr d child height (fullEnv emptyEnv) x
    | _ => Invalid end;
  take value <- checked (comb_port_layout q) v;
  Done (comb_port_symbol q,value).
Definition maskedExternalOutput d parent height path env e supplied outputs row :=
  let p := snd row in
  take q <- require (namedPort supplied (port_name p));
  take v <- fetch (lookup (enter outputs) (InstanceSlot (comb_port_symbol q)));
  take value <- checked (comb_port_layout q) v;
  take binding <- require (bindingFor e (fst row));
  take w <- captureOutput d parent height env binding value;
  Done (match w with None => [] | Some (a,v) => [scoped path a v] end).
Definition maskedExternalCall d clocks etrs height parent child path snapshot
    : Result (HMap * CombEffect) :=
  take blackbox <- require (etrs child);
  if externalInterface d clocks child blackbox then
    take env <- partialNode path snapshot;
    take node <- require (descend path (treeData snapshot));
    take opaque <- require (HMap.child node child);
    take e <- require (entry d child);
    take inputs <- finishIndependent (map
      (maskedExternalInput d parent child height env e (comb_inputs blackbox))
      (dataInputs d clocks child));
    let result := comb_step blackbox (packInputs inputs) opaque in
    take writes <- finishIndependent (map
      (maskedExternalOutput d parent height path env e (comb_outputs blackbox) (snd result))
      (dataOutputs d child));
    Done (fst result,concat writes)
  else Invalid.
Definition processEffect d path height p env :=
  take result <- activateFootprintChecked d height p env;
  match result with
  | ((after,written),[]) =>
      Done (map (fun w => scoped path (fst w) (snd w)) written)
  | _ => Invalid end.
Definition runDriver d clocks etrs height driver snapshot : Result CombEffect :=
  let path := driver_path driver in
  take env <- partialNode path snapshot;
  match driver_body driver with
  | ContinuousDriver owner c =>
      take a <- resolveTarget d owner height env (continuous_target c);
      take v <- runExpr d owner height env (continuous_value c);
      take ignored <- store d env a v; Done [scoped path a v]
  | ProcessDriver id =>
      take p <- require (table_lookup process_id_eq_dec id (process_table d));
      processEffect d path height p env
  | InputDriver parent child id binding =>
      take p <- require (table_lookup port_id_eq_dec id (port_table d));
      take l <- require (shapeOf d (port_type p));
      take value <- match binding with
        | InputValue x => runExpr d parent height env x
        | InputDefault x => take sub <- partialNode (path++[child]) snapshot;
            runExpr d child height sub x
        | _ => Invalid end;
      take v <- checked l value;
      Done [scoped (path++[child]) (RootAt l (InstanceSlot (port_internal p))) v]
  | OutputDriver parent child id binding =>
      take p <- require (table_lookup port_id_eq_dec id (port_table d));
      take sub <- partialNode (path++[child]) snapshot;
      take value <- readPartial sub (InstanceSlot (port_internal p));
      take w <- captureOutput d parent height env binding value;
      Done (match w with Some (a,v) => [scoped path a v] | None => [] end)
  | ExternalDriver parent child =>
      take result <- maskedExternalCall d clocks etrs height parent child path snapshot;
      Done (snd result)
  end.
Definition partialIdentical a b :=
  snapshotIdentical (treeData a) (treeData b) &&
  snapshotIdentical (treeMasks a) (treeMasks b).
Lemma partialIdentical_spec a b : partialIdentical a b = true <-> a = b.
Proof.
  unfold partialIdentical. rewrite andb_true_iff, !snapshotIdentical_spec.
  destruct a,b; cbn; split; [intros [-> ->]; reflexivity|intro H; inversion H; auto].
Qed.
Definition partialOutputsBound d snap :=
  match partialNode [] snap with
  | Done e => outputsBound d (save (treeData snap) (fullProjection e))
  | _ => false end.
Definition round d clocks etrs height snap :=
  finishRound (mergeEffects d) snap
    (map (fun driver => runDriver d clocks etrs height driver snap)
      (enumerateDrivers d clocks (selectedExternal etrs))).
Definition runTypedDesign d clocks (etrs : CombExternals) n height
    (initial : Result PartialHMap) : Result PartialHMap :=
  if uniqueInputTargets d && uniqueActivePortInternals d then
    take snap <- initial;
    settleLoop partialIdentical (partialOutputsBound d)
      (round d clocks etrs height) n snap
  else Invalid.

Theorem round_permutation d clocks etrs height snap order :
  Permutation (enumerateDrivers d clocks (selectedExternal etrs)) order ->
  round d clocks etrs height snap =
    finishRound (mergeEffects d) snap
      (map (fun driver => runDriver d clocks etrs height driver snap) order).
Proof.
  intro P. apply finishRound_permutation;
    [intros; now apply mergeEffects_permutation|now apply Permutation_map].
Qed.
Theorem runTypedDesign_sound d clocks etrs n height initial settled :
  runTypedDesign d clocks etrs n height initial = Done settled ->
  partialOutputsBound d settled = true /\
  round d clocks etrs height settled = Done (settled,false).
Proof.
  unfold runTypedDesign.
  destruct (uniqueInputTargets d && uniqueActivePortInternals d); [|discriminate].
  destruct initial; cbn; try discriminate.
  intro H. apply settleLoop_sound in H as [_ [F O]]; [auto|].
  intros; now apply partialIdentical_spec.
Qed.

Lemma finishRound_successful_merge {Snapshot Effect}
    (merge : Snapshot -> list Effect -> Result Snapshot) snap rs after p :
  finishRound merge snap rs = Done (after,p) ->
  merge snap (effects rs) = Done after.
Proof.
  unfold finishRound.
  destruct (merge snap (effects rs)) as [mid| | | |] eqn:M;
    destruct (Nat.max _ _) as [|[|[|rank]]]; cbn [next raiseHard];
    try discriminate. intro E; inversion E; subst; reflexivity.
Qed.
Theorem round_inflationary d clocks etrs height snap after p :
  round d clocks etrs height snap = Done (after,p) ->
  SnapshotRefines snap after.
Proof.
  intro R. apply finishRound_successful_merge in R.
  eapply mergeEffects_inflationary; exact R.
Qed.
Theorem round_strict_growth d clocks etrs height snap after p :
  round d clocks etrs height snap = Done (after,p) -> after <> snap ->
  knownCount snap < knownCount after.
Proof.
  intro R. apply finishRound_successful_merge in R.
  now apply (mergeEffects_strict_growth _ _ _ _ R).
Qed.
Theorem round_no_growth_identical d clocks etrs height snap after p :
  round d clocks etrs height snap = Done (after,p) ->
  knownCount after <= knownCount snap -> after = snap.
Proof.
  intro R. apply finishRound_successful_merge in R.
  now apply (mergeEffects_no_growth_identical _ _ _ _ R).
Qed.
Theorem concreteReachable_inflationary d clocks etrs height initial after :
  Reachable (round d clocks etrs height) initial after ->
  SnapshotRefines initial after.
Proof.
  intro R. induction R.
  - apply snapshotRefines_refl.
  - eapply snapshotRefines_trans; [exact IHR|].
    eapply round_inflationary; exact H.
Qed.

(** The leastness below is over the actual deterministic settling orbit.
    No unproved monotonicity of an arbitrary opaque [comb_step] is assumed. *)
Lemma concreteFixed_stays d clocks etrs height fixed p target :
  round d clocks etrs height fixed = Done (fixed,p) ->
  Reachable (round d clocks etrs height) fixed target -> target = fixed.
Proof.
  intros F R. induction R; [reflexivity|].
  subst before. rewrite F in H. inversion H; reflexivity.
Qed.
Definition totalAdvance d clocks etrs height snap :=
  match round d clocks etrs height snap with
  | Done (after,_) => after | _ => snap end.
Lemma concreteReachable_iter d clocks etrs height start target :
  Reachable (round d clocks etrs height) start target ->
  exists n, Nat.iter n (totalAdvance d clocks etrs height) start = target.
Proof.
  intro R. induction R.
  - exists 0; reflexivity.
  - destruct IHR as [n E]. exists (S n). rewrite Nat.iter_succ,E.
    unfold totalAdvance. now rewrite H.
Qed.
Lemma totalAdvance_fixed d clocks etrs height s p :
  round d clocks etrs height s = Done (s,p) ->
  forall n, Nat.iter n (totalAdvance d clocks etrs height) s = s.
Proof.
  intros F n. induction n; [reflexivity|].
  rewrite Nat.iter_succ,IHn. unfold totalAdvance. now rewrite F.
Qed.
Theorem concreteFixed_unique d clocks etrs height start a b pa pb :
  Reachable (round d clocks etrs height) start a ->
  Reachable (round d clocks etrs height) start b ->
  round d clocks etrs height a = Done (a,pa) ->
  round d clocks etrs height b = Done (b,pb) -> a = b.
Proof.
  intros A B FA FB.
  apply concreteReachable_iter in A as [n A].
  apply concreteReachable_iter in B as [m B].
  destruct (Nat.le_ge_cases n m) as [L|L].
  - replace m with ((m-n)+n) in B by lia.
    rewrite Nat.iter_add,A in B.
    rewrite (totalAdvance_fixed _ _ _ _ _ _ FA) in B. exact B.
  - replace n with ((n-m)+m) in A by lia.
    rewrite Nat.iter_add,B in A.
    rewrite (totalAdvance_fixed _ _ _ _ _ _ FB) in A. symmetry; exact A.
Qed.
Theorem concreteFixed_least_reachable d clocks etrs height start fixed candidate p q :
  Reachable (round d clocks etrs height) start fixed ->
  Reachable (round d clocks etrs height) start candidate ->
  round d clocks etrs height fixed = Done (fixed,p) ->
  round d clocks etrs height candidate = Done (candidate,q) ->
  SnapshotRefines fixed candidate.
Proof.
  intros R C F G.
  assert (fixed = candidate) by (eapply concreteFixed_unique; eauto).
  subst. apply snapshotRefines_refl.
Qed.

(** All slots in the stored hierarchy, including opaque descendants, are
    counted. This endpoint bound requires no design-table depth assumption. *)
Inductive StrictRounds d clocks etrs height : nat -> PartialHMap -> PartialHMap -> Prop :=
| strictRounds_zero : forall s, StrictRounds d clocks etrs height 0 s s
| strictRounds_next : forall n start before after p,
    StrictRounds d clocks etrs height n start before ->
    round d clocks etrs height before = Done (after,p) -> after <> before ->
    StrictRounds d clocks etrs height (S n) start after.
Theorem strictRounds_rank d clocks etrs height n start after :
  StrictRounds d clocks etrs height n start after ->
  knownCount start + n <= knownCount after.
Proof.
  intro R. induction R; [lia|].
  pose proof (round_strict_growth _ _ _ _ _ _ _ H H0). lia.
Qed.
Theorem strictRounds_capacity_bound d clocks etrs height n start after :
  StrictRounds d clocks etrs height n start after ->
  n <= laneCapacity after - knownCount start.
Proof.
  intro R. pose proof (strictRounds_rank _ _ _ _ _ _ _ R).
  pose proof (knownCount_bounded after). lia.
Qed.
