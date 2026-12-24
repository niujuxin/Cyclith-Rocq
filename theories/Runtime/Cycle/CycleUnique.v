From Stdlib Require Import List Arith Lia Sorting.Permutation.
Require Import Cyclith.IR.IR.
Require Export Cyclith.Runtime.Cycle.DesignCertificate.
Require Import Cyclith.Runtime.Comb.NativeRounds Cyclith.Runtime.Cycle.NativeConvergence.
Require Import Cyclith.Runtime.Edge.EdgeStable
  Cyclith.Runtime.Comb.DriverSemantics
  Cyclith.Runtime.Edge.EdgeCorrectness
  Cyclith.Runtime.Comb.CombSettling
  Cyclith.Runtime.Comb.ExternalComb
  Cyclith.Runtime.Comb.ConcreteComb.

(* Both the opaque cut and the selected occurrence are independent of height. *)
Theorem concreteExternal_absence_height rt h k settled j :
  concreteExternal rt h settled j = None <->
  concreteExternal rt k settled j = None.
Proof.
  unfold concreteExternal.
  destruct (importedComb (concrete_imports rt) j); split; congruence.
Qed.

Theorem concreteExternal_success_upward rt h k settled j u :
  h <= k -> concreteExternal rt h settled j = Some (Done u) ->
  concreteExternal rt k settled j = Some (Done u).
Proof.
  intros Le. unfold concreteExternal.
  destruct (importedComb (concrete_imports rt) j); [|discriminate].
  destruct (find (externalOccurrence j)
    (enumerateDrivers (concrete_design rt) (concrete_clocks rt)
      (selectedExternal (importedComb (concrete_imports rt))))) as [driver|];
    [|discriminate].
  destruct (driver_body driver); try discriminate.
  destruct (externalCall (concrete_design rt) (concrete_clocks rt)
    (importedComb (concrete_imports rt)) h parent child
    (driver_path driver) settled) as [result| | | |] eqn:Call;
    cbn; try discriminate.
  intro E. rewrite (externalCall_stable _ _ _ _ _ _ _ _ _ _ Le Call).
  exact E.
Qed.

Corollary concreteExternal_extends rt h k settled :
  h <= k -> EdgeExternalExtends
    (concreteExternal rt h settled) (concreteExternal rt k settled).
Proof.
  intro Le. split.
  - intros j u E. eapply concreteExternal_success_upward; eassumption.
  - intros j E. now apply (proj1 (concreteExternal_absence_height rt h k settled j)).
Qed.

(* Derive the opaque-instance mask from the actual import domain, not a caller edge hook. *)
Lemma concreteExternal_reach_fits rt h settled :
  TreeFitsEtrs (concrete_design rt) (rtStates rt)
    (rootInstance (concrete_design rt)) settled ->
  EdgeReachFits (concrete_design rt) (concreteExternal rt h settled)
    (rootInstance (concrete_design rt)) settled.
Proof.
  intro T. eapply TreeFitsEtrs_EdgeReachFits; [|exact T].
  intros j E. unfold concreteExternal, importedComb in E.
  unfold rtStates, checkedStates, importedChecks.
  destruct (concrete_imports rt j); cbn in *; congruence.
Qed.

Theorem concrete_isolated_edge_exact rt h ports settled result :
  TreeFitsEtrs (concrete_design rt) (rtStates rt)
    (rootInstance (concrete_design rt)) settled ->
  (IsolatedEdgePhase (concrete_design rt) (concreteExternal rt h settled)
    (localEdges (concrete_design rt)) h ports settled result <->
   result = EdgePhase (concrete_design rt) (concreteExternal rt h settled)
     h ports settled).
Proof.
  intro T. apply (EdgePhase_isolated_exact _ (concrete_static_valid rt) _ _
    (fun _ => Permutation_refl _)).
  now apply concreteExternal_reach_fits.
Qed.

Theorem concrete_edge_success_upward rt h k ports settled result :
  h <= k ->
  EdgePhase (concrete_design rt) (concreteExternal rt h settled) h ports settled = Done result ->
  EdgePhase (concrete_design rt) (concreteExternal rt k settled) k ports settled = Done result.
Proof.
  intros Le E. eapply EdgePhase_success_upward;
    [apply concreteExternal_extends; exact Le|exact Le|exact E].
Qed.

(* No finite settling budget or import-patch hypothesis is needed here. *)
Theorem DesignCycle_deterministic rt i s u o u' o' :
  DesignCycle rt i s u o -> DesignCycle rt i s u' o' -> u = u' /\ o = o'.
Proof.
  intros [inputs [ports [settled [I [P [C [T [h E]]]]]]]]
    [inputs' [ports' [settled' [I' [P' [C' [T' [k E']]]]]]]].
  assert (ports' = ports) by congruence. subst ports'.
  assert (settled' = settled) by (eapply native_combSettled_unique; eassumption).
  subst settled'.
  apply (proj1 (concrete_isolated_edge_exact rt h ports settled _ T)) in E.
  apply (proj1 (concrete_isolated_edge_exact rt k ports settled _ T')) in E'.
  symmetry in E, E'.
  pose proof (concrete_edge_success_upward rt h (Nat.max h k) ports settled
    (u,o) (Nat.le_max_l h k) E) as A.
  pose proof (concrete_edge_success_upward rt k (Nat.max h k) ports settled
    (u',o') (Nat.le_max_r h k) E') as B.
  assert ((u,o) = (u',o')) by congruence. now injection H.
Qed.

(* The isolated edge and all combinational barriers can use one common
   height. No common bound across different input/state pairs is implied. *)
Theorem DesignCycle_exact rt i s u o : DesignCycle rt i s u o <->
  exists n h, forall m k, n <= m -> h <= k -> concreteCycleRun rt m k i s = Done (u,o).
Proof.
  split.
  - intros [ins [ports [t [I [P [C [T [h E]]]]]]]].
    apply (proj1 (concrete_isolated_edge_exact rt h ports t _ T)) in E.
    destruct (proj1 (concreteSettle_exact rt i s t) C) as [n [j Settle]].
    exists n,(h+j). intros m k M K. unfold concreteCycleRun.
    rewrite I,P,(Settle m k M ltac:(lia)). cbn [next].
    eapply concrete_edge_success_upward with (h := h); [lia|now symmetry].
  - intros [n [h H]]. specialize (H n h (le_n _) (le_n _)).
    destruct (concreteCycleRun_stages _ _ _ _ _ _ _ H)
      as [ins [ports [t [I [P [S _]]]]]].
    pose proof (concreteSettle_sound _ _ _ _ _ _ S) as C.
    pose proof (concreteSettled_fits _ _ _ _ C) as T.
    exists ins,ports,t. split; [exact I|]. split; [exact P|]. split; [exact C|].
    split; [exact T|]. exists h.
    apply (proj2 (concreteCycleRun_isolated _ _ _ _ _ _ _ _ _ I P S T)). now symmetry.
Qed.
