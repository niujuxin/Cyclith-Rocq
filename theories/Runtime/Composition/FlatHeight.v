From Stdlib Require Import List Bool Lia.
From Cyclith.Runtime Require Export Composition.FlatHeightDriver
  Composition.IsolatedSubtree.
From Cyclith.Runtime Require Import Comb.FixedPoint.
From Cyclith Require Import Activation.Proofs.Operands.
Import ListNotations.

Lemma flatHeight_results {A} (xs ys : list (Result A)) :
  Forall2 CompletedRefines xs ys -> CombSettling.hardErrors xs = 0 -> xs = ys.
Proof.
  intros H Z. pose proof (hardErrors_zero_completed xs Z) as F.
  clear Z. induction H; inversion F; subst; auto.
  f_equal; [symmetry; apply H; assumption || reflexivity|auto].
Qed.

Lemma flatHeight_aggregate {A X} (f g : X -> Result A) xs :
  (forall x v, f x = Done v -> g x = Done v) -> forall vs,
  Result.aggregate (map f xs) = Done vs -> Result.aggregate (map g xs) = Done vs.
Proof.
  intro H. induction xs as [|x xs IH]; intros vs R; [exact R|].
  cbn [map Result.aggregate] in R |- *.
  destruct (f x) as [v| | | |] eqn:E;
    destruct (Result.aggregate (map f xs)) as [tail| | | |] eqn:T;
    cbn [failure joinFailure raiseError] in R; try discriminate.
  rewrite (H _ _ E), (IH _ eq_refl). exact R.
Qed.

Theorem edgeLocal_height d owner h k snapshot u : h <= k ->
  edgeLocal d owner h snapshot = Done u ->
  edgeLocal d owner k snapshot = Done u.
Proof.
  intros L. unfold edgeLocal,edgeLocalWith.
  intro R. apply next_done in R as [effects [E R]].
  assert (E' : Result.aggregate (map (isolatedEdge d k (partialEnter snapshot)) (localEdges d owner)) = Done effects).
  { eapply flatHeight_aggregate; [|exact E]. intros p v P.
    unfold isolatedEdge in *. apply next_done in P as [a [A P]].
    rewrite <- (activateFootprintChecked_height d h k p (partialEnter snapshot) L ltac:(rewrite A; discriminate)).
    now rewrite A. }
  now rewrite E'.
Qed.

Definition FlatHeightExternal (a b : InstanceId -> option (Result FlopsUpdate)) :=
  forall j, match a j,b j with
  | None,None => True
  | Some x,Some y => forall u, x = Done u -> y = Done u
  | _,_ => False end.

Theorem edgeTree_height d a b fuel h k owner snapshot u : h <= k ->
  FlatHeightExternal a b ->
  edgeTree d a fuel h owner snapshot = Done u ->
  edgeTree d b fuel k owner snapshot = Done u.
Proof.
  intros L X. revert owner snapshot u. induction fuel as [|fuel IH];
    intros owner snapshot u; cbn [edgeTree];
    specialize (X owner) as O;
    destruct (a owner) as [x|]; destruct (b owner) as [y|];
    try contradiction; try (apply O); try discriminate.
  destruct (entry d owner) as [occ|]; [|discriminate].
  intro R. apply next_done in R as [updates [U R]].
  assert (U' : Result.aggregate
    ((take v <- edgeLocal d owner k snapshot; Done (owner,v)) ::
    map (fun j => take sub <- partialChild snapshot j;
      take v <- edgeTree d b fuel k j sub; Done (j,v)) (selected_children occ)) = Done updates).
  { replace (map (fun j => take sub <- partialChild snapshot j;
      take v <- edgeTree d b fuel k j sub; Done (j,v)) (selected_children occ)) with
      (map (fun oj => match oj with
      | None => take v <- edgeLocal d owner k snapshot; Done (owner,v)
      | Some j => take sub <- partialChild snapshot j;
        take v <- edgeTree d b fuel k j sub; Done (j,v) end)
      (map (@Some InstanceId) (selected_children occ))) by (rewrite map_map; reflexivity).
    change (Result.aggregate (map (fun oj => match oj with
      | None => take v <- edgeLocal d owner k snapshot; Done (owner,v)
      | Some j => take sub <- partialChild snapshot j;
        take v <- edgeTree d b fuel k j sub; Done (j,v) end)
      (None :: map (@Some InstanceId) (selected_children occ))) = Done updates).
    eapply flatHeight_aggregate with (f := fun oj => match oj with
      | None => take v <- edgeLocal d owner h snapshot; Done (owner,v)
      | Some j => take sub <- partialChild snapshot j;
        take v <- edgeTree d a fuel h j sub; Done (j,v) end).
    - intros [j|] v V.
      + apply next_done in V as [sub [S V]]. rewrite S. cbn [next].
        apply next_done in V as [z [Z V]]. rewrite (IH _ _ _ Z). exact V.
      + apply next_done in V as [z [Z V]]. rewrite (edgeLocal_height _ _ _ _ _ _ L Z). exact V.
    - cbn [map]. rewrite map_map. exact U. }
  rewrite U'. exact R.
Qed.

Theorem round_height d clocks boxes n m snap result : n <= m ->
  round d clocks boxes n snap = Done result ->
  round d clocks boxes m snap = Done result.
Proof.
  intros L R. unfold round in *.
  assert (Z : CombSettling.hardErrors
    (map (fun dr => runDriver d clocks boxes n dr snap)
      (enumerateDrivers d clocks (selectedExternal boxes))) = 0).
  { unfold finishRound in R.
    destruct (Nat.max _ _) as [|[|[|rank]]] eqn:E; try discriminate. lia. }
  assert (E : map (fun dr => runDriver d clocks boxes n dr snap)
      (enumerateDrivers d clocks (selectedExternal boxes)) =
    map (fun dr => runDriver d clocks boxes m dr snap)
      (enumerateDrivers d clocks (selectedExternal boxes))).
  { apply flatHeight_results; [|exact Z].
    clear Z R. induction (enumerateDrivers d clocks (selectedExternal boxes)); cbn; constructor; auto.
    apply runDriver_height; exact L. }
  now rewrite <- E.
Qed.

Lemma flatHeight_settleLoop {A} equal outputs (f g : A -> Result (A * bool)) n :
  (forall s r, f s = Done r -> g s = Done r) -> forall s t,
  settleLoop equal outputs f n s = Done t ->
  settleLoop equal outputs g n s = Done t.
Proof.
  intro H. induction n; intros s t R; cbn [settleLoop] in *; [discriminate|].
  destruct (f s) as [[a p]| | | |] eqn:E; cbn [next] in R; try discriminate.
  rewrite (H _ _ E). cbn [next fst snd] in R |- *. destruct (equal a s); [exact R|now apply IHn].
Qed.

Theorem maskedSettle_height d clocks imports n h k i s t : h <= k ->
  maskedSettle d clocks imports n h i s = Done t ->
  maskedSettle d clocks imports n k i s = Done t.
Proof.
  intros L. unfold maskedSettle,runCapacityDesign.
  destruct (uniqueInputTargets d && uniqueActivePortInternals d); [|discriminate].
  destruct (initialMaskedCycle d clocks (cycleChecks imports) i s); cbn [next]; try discriminate.
  unfold settleCapacityFrom. destruct (N.leb _ _); [|discriminate].
  apply flatHeight_settleLoop. intros snap result R.
  unfold capacityRound in *. apply next_done in R as [r [Run R]].
  rewrite (round_height _ _ _ _ _ _ _ L Run). exact R.
Qed.

Theorem maskedSettle_unique d clocks imports n h m k i s t t' :
  maskedSettle d clocks imports n h i s = Done t ->
  maskedSettle d clocks imports m k i s = Done t' -> t = t'.
Proof.
  intros A B.
  pose proof (@maskedSettle_height d clocks imports n h (h+k) i s t ltac:(lia) A) as C.
  pose proof (@maskedSettle_height d clocks imports m k (h+k) i s t' ltac:(lia) B) as D.
  unfold maskedSettle in C,D.
  destruct (initialMaskedCycle d clocks (cycleChecks imports) i s); try
    (unfold runCapacityDesign in C; destruct (_ && _); discriminate).
  eapply capacity_design_unique; eauto.
Qed.

Lemma externalUpdate_height d clocks imports h k settled : h <= k ->
  FlatHeightExternal (externalUpdate d clocks imports h settled)
    (externalUpdate d clocks imports k settled).
Proof.
  intros L j. unfold externalUpdate.
  destruct (importedComb imports j); [|exact I].
  destruct (find (externalOccurrence j) (enumerateDrivers d clocks (selectedExternal (importedComb imports)))) as [dr|];
    [|intros; discriminate].
  destruct (driver_body dr); try (intros; discriminate).
  intros u R. apply next_done in R as [pair [P R]].
  rewrite (maskedExternalCall_height _ _ _ L _ _ _ _ _ _ _ P). exact R.
Qed.

Lemma EdgePhase_height d a b h k ports settled result : h <= k ->
  FlatHeightExternal a b -> EdgePhase d a h ports settled = Done result ->
  EdgePhase d b k ports settled = Done result.
Proof.
  intros L X. unfold EdgePhase.
  pose proof (X (rootInstance d)) as Root.
  destruct (a (rootInstance d)); [discriminate|].
  destruct (b (rootInstance d)); [contradiction|].
  destruct (edgeTree d a (length (instance_table d)) h (rootInstance d) settled) as [u| | | |] eqn:E;
    destruct (extractPartialOutputs ports settled) as [o| | | |] eqn:O;
    cbn [Result.aggregate failure joinFailure raiseError next]; try discriminate.
  rewrite (edgeTree_height _ _ _ _ _ _ _ _ _ L X E).
  cbn [Result.aggregate failure joinFailure next]. auto.
Qed.

Theorem concreteMaskedCycleRun_deterministic rt n h m k i s u o v p :
  concreteMaskedCycleRun rt n h i s = Done (u,o) ->
  concreteMaskedCycleRun rt m k i s = Done (v,p) -> u=v /\ o=p.
Proof.
  unfold concreteMaskedCycleRun,runMasked.
  destruct (concreteInputs rt); cbn [next]; try discriminate.
  destruct (concreteOutputs rt) as [ports| | | |]; cbn [next]; try discriminate.
  intros A B. apply next_done in A as [t [A E]].
  apply next_done in B as [t' [B F]].
  assert (t=t') by (eapply maskedSettle_unique; eauto). subst t'.
  pose proof (EdgePhase_height _ _ _ h (h+k) _ _ _ ltac:(lia)
    (externalUpdate_height (concrete_design rt) (concrete_clocks rt) (concrete_imports rt) h (h+k) t ltac:(lia)) E) as G.
  pose proof (EdgePhase_height _ _ _ k (h+k) _ _ _ ltac:(lia)
    (externalUpdate_height (concrete_design rt) (concrete_clocks rt) (concrete_imports rt) k (h+k) t ltac:(lia)) F) as H.
  split; congruence.
Qed.

Theorem IsolatedCycle_deterministic d clocks j i s u o v p :
  IsolatedCycle d clocks j i s u o ->
  IsolatedCycle d clocks j i s v p -> u=v /\ o=p.
Proof.
  intros [n [h [t [ports [A [P [E O]]]]]]]
    [m [k [t' [ports' [B [Q [F V]]]]]]].
  assert (t=t') by (eapply maskedSettle_unique; eauto). subst t'.
  assert (ports=ports') by congruence. subst ports'.
  assert (X : FlatHeightExternal (fun _ => None) (fun _ => None)) by (intro; exact I).
  pose proof (edgeTree_height _ _ _ _ h (h+k) _ _ _ ltac:(lia) X E) as G.
  pose proof (edgeTree_height _ _ _ _ k (h+k) _ _ _ ltac:(lia) X F) as H.
  split; congruence.
Qed.
