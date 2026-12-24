From Stdlib Require Import List Arith Lia.
Require Import Cyclith.Activation.Proofs.Operands.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Check.
Require Import Cyclith.Runtime.Cycle.MTrs.
Require Import Cyclith.Runtime.Cycle.CycleUnique.
Require Import Cyclith.Runtime.Comb.NativeRounds.
Require Import Cyclith.Runtime.Cycle.NativeConvergence.
Require Import Cyclith.Runtime.Edge.EdgeStable.
Require Import Cyclith.Runtime.Comb.ConcreteComb.
Require Import Cyclith.Runtime.Comb.ExternalComb.
Require Import Cyclith.Runtime.Comb.CombSettling.
Import ListNotations.

(* A flat child view retains every table and changes only the root set. *)
Definition projectRoot (d : TypedDesign) (j : InstanceId) : TypedDesign :=
  {| type_table := type_table d;
     field_table := field_table d;
     symbol_table := symbol_table d;
     scope_table := scope_table d;
     definition_table := definition_table d;
     function_table := function_table d;
     package_table := package_table d;
     process_table := process_table d;
     port_table := port_table d;
     instance_table := instance_table d;
     design_roots := {| ne_head := j; ne_tail := [] |} |}.


Definition flatSettleAt (d : TypedDesign) (clocks : list SymbolId)
    (j : InstanceId) (n h : nat) (i s : HMap) : Result HMap :=
  runTypedDesign (projectRoot d j) clocks (fun _ => None) n h
    (initialCycle (projectRoot d j) clocks (fun _ => None) i s).

Definition FlatAt (d : TypedDesign) (clocks : list SymbolId) (j : InstanceId)
    (i s t : HMap) : Prop := exists n h, flatSettleAt d clocks j n h i s = Done t.

Definition IsolatedCycle (d : TypedDesign) (clocks : list SymbolId)
    (j : InstanceId) (i s u o : HMap) : Prop :=
  exists t h ports,
    FlatAt d clocks j i s t /\
    describePorts d (dataOutputs d j) = Done ports /\
    edgeTree d (fun _ => None) (length (instance_table d)) h j t = Done u /\
    extractOutputs ports t = Done o.

Lemma flatSettleAt_semantic d clocks j n h i s t :
  flatSettleAt d clocks j n h i s = Done t ->
  CombSettled
    (typedDesignRuntime (projectRoot d j) clocks (fun _ => None)
      (initialCycle (projectRoot d j) clocks (fun _ => None) i s)) t.
Proof.
  unfold flatSettleAt, runTypedDesign, typedDesignRuntime.
  unfold runConcrete.
  apply settle_sound.
Qed.

Theorem FlatAt_unique d clocks j i s t t' :
  FlatAt d clocks j i s t -> FlatAt d clocks j i s t' -> t = t'.
Proof.
  intros [n [h A]] [n' [h' B]].
  pose proof (flatSettleAt_semantic d clocks j n h i s t A) as SA.
  pose proof (flatSettleAt_semantic d clocks j n' h' i s t' B) as SB.
  exact (Cyclith.Runtime.Comb.NativeRounds.native_combSettled_unique
    (projectRoot d j) clocks (fun _ => None)
    (initialCycle (projectRoot d j) clocks (fun _ => None) i s) t t' SA SB).
Qed.

Theorem edgeTree_height_success_upward d h k j t u :
  h <= k ->
  edgeTree d (fun _ => None) (length (instance_table d)) h j t = Done u ->
  edgeTree d (fun _ => None) (length (instance_table d)) k j t = Done u.
Proof.
  intros L E.
  assert (Ext : EdgeExternalExtends (fun _ => None) (fun _ => None)).
  { split.
    - intros owner update H. discriminate.
    - intros owner H. reflexivity. }
  exact (edgeTree_success_upward d (fun _ => None) (fun _ => None)
    (length (instance_table d)) h k j t u Ext L E).
Qed.

Theorem edgeTree_fuel_success_upward d external n m height j t u :
  n <= m ->
  edgeTree d external n height j t = Done u ->
  edgeTree d external m height j t = Done u.
Proof.
  revert m j t u. induction n as [|n IH]; intros [|m] j t u Le Run.
  - exact Run.
  - cbn [edgeTree] in Run |- *.
    destruct (external j); [exact Run|discriminate].
  - inversion Le.
  - cbn [edgeTree] in Run |- *.
    destruct (external j) as [cut|] eqn:X.
    + exact Run.
    + destruct (entry d j) as [occ|] eqn:E.
      * destruct (aggregate
        ((take here <- edgeLocal d j height t; Done (j,here)) ::
         map (fun childId =>
           take snapshot <- fetch (child t childId);
           take childUpdate <- edgeTree d external n height childId snapshot;
           Done (childId,childUpdate)) (selected_children occ)))
        as [updates| | | |] eqn:OldAgg; try discriminate.
      destruct updates as [|[owner here] below]; try discriminate.
      assert (NewAgg : aggregate
        ((take here' <- edgeLocal d j height t; Done (j,here')) ::
         map (fun childId =>
           take snapshot <- fetch (child t childId);
           take childUpdate <- edgeTree d external m height childId snapshot;
           Done (childId,childUpdate)) (selected_children occ)) = Done ((owner,here)::below)).
      { eapply edge_aggregate_transport with
          (xs := (take here' <- edgeLocal d j height t; Done (j,here')) ::
            map (fun childId =>
              take snapshot <- fetch (child t childId);
              take childUpdate <- edgeTree d external n height childId snapshot;
              Done (childId,childUpdate)) (selected_children occ)).
        - constructor.
          + auto.
          + clear OldAgg Run. induction (selected_children occ) as [|childId rest IHrest];
              cbn [map]; constructor; [|exact IHrest].
            intros pair H. destruct (fetch (child t childId)) as [snapshot| | | |] eqn:F;
              cbn in H; try discriminate.
            apply next_done in H as [update [U Hpair]].
            cbn [next]. rewrite (IH m childId snapshot update ltac:(lia) U). exact Hpair.
        - exact OldAgg. }
        rewrite NewAgg. exact Run.
      * discriminate.
Qed.

Theorem IsolatedCycle_deterministic d clocks j i s u o u' o' :
  IsolatedCycle d clocks j i s u o ->
  IsolatedCycle d clocks j i s u' o' -> u = u' /\ o = o'.
Proof.
  intros [t [h [ports [F [P [E O]]]]]]
         [t' [h' [ports' [F' [P' [E' O']]]]]].
  assert (ports' = ports) by congruence. subst ports'.
  assert (t' = t) by (eapply FlatAt_unique; eassumption). subst t'.
  pose proof (edgeTree_height_success_upward d h (Nat.max h h') j t u
    (Nat.le_max_l h h') E) as A.
  pose proof (edgeTree_height_success_upward d h' (Nat.max h h') j t u'
    (Nat.le_max_r h h') E') as B.
  split; [congruence|]. congruence.
Qed.

(* Finite witnesses keep the two resource bounds visible. *)
Definition isolatedRun (d : TypedDesign) (clocks : list SymbolId)
    (j : InstanceId) (n h : nat) (i s : HMap) (u o : HMap) : Prop :=
  exists t ports,
    flatSettleAt d clocks j n h i s = Done t /\
    describePorts d (dataOutputs d j) = Done ports /\
    edgeTree d (fun _ => None) (length (instance_table d)) h j t = Done u /\
    extractOutputs ports t = Done o.

Theorem isolatedRun_sound d clocks j n h i s u o :
  isolatedRun d clocks j n h i s u o -> IsolatedCycle d clocks j i s u o.
Proof.
  intros [t [ports [Settle [Ports [Edge Outputs]]]]].
  exists t,h,ports. repeat split.
  - now exists n,h.
  - exact Ports.
  - exact Edge.
  - exact Outputs.
Qed.

Theorem isolatedRun_flatSettleAt d clocks j n h i s t ports u o :
  flatSettleAt d clocks j n h i s = Done t ->
  describePorts d (dataOutputs d j) = Done ports ->
  edgeTree d (fun _ => None) (length (instance_table d)) h j t = Done u ->
  extractOutputs ports t = Done o ->
  IsolatedCycle d clocks j i s u o.
Proof.
  intros Settle Ports Edge Outputs.
  apply (isolatedRun_sound d clocks j n h i s u o).
  exists t,ports. repeat split; assumption.
Qed.

Theorem flat_edge_unique d n m h k j t u v :
  edgeTree d (fun _ => None) n h j t = Done u ->
  edgeTree d (fun _ => None) m k j t = Done v -> u = v.
Proof.
  intros U V. assert (Ext : EdgeExternalExtends (fun _ => None) (fun _ => None))
    by (split; auto).
  pose proof (edgeTree_fuel_success_upward _ _ n (n+m) _ _ _ _ ltac:(lia) U) as A.
  pose proof (edgeTree_fuel_success_upward _ _ m (n+m) _ _ _ _ ltac:(lia) V) as B.
  pose proof (edgeTree_success_upward _ _ _ _ h (h+k) _ _ _ Ext ltac:(lia) A).
  pose proof (edgeTree_success_upward _ _ _ _ k (h+k) _ _ _ Ext ltac:(lia) B). congruence.
Qed.
