From Stdlib Require Import List String FMapPositive.
From Cyclith Require Import IR.IR.
From Cyclith.Runtime Require Export Composition.CorrespondenceBase
  Composition.SubIso Composition.IsolatedSubtree.
Import ListNotations.

Inductive CycleSubSource :=
| StandaloneSource (rt : ConcreteCycleRuntime) (n h : nat)
| ProjectedSource (d : TypedDesign) (clocks : list SymbolId) (j : InstanceId).
Definition sourceDesign sub := match sub with
  | StandaloneSource rt _ _ => concrete_design rt | ProjectedSource d _ j => projectRoot d j end.
Definition sourceClocks sub := match sub with
  | StandaloneSource rt _ _ => concrete_clocks rt | ProjectedSource _ clocks _ => clocks end.
Definition sourceView sub := match sub with
  | StandaloneSource rt _ _ => Standalone rt | ProjectedSource d clocks j => Projection d clocks j end.
Definition sourceCycle sub i s u o : Prop := match sub with
  | StandaloneSource rt n h => concreteMaskedCycleRun rt n h i s = Done (u,o)
  | ProjectedSource d clocks j => IsolatedCycle d clocks j i s u o end.

Record SubDesignCorrespondence sub d clocks j r (domain : HMap -> HMap -> Prop)
    si so pi po : Prop := {
  correspondence_schema : StateSchema (sourceDesign sub) d
    (rootInstance (sourceDesign sub)) j r;
  correspondence_ports : BoundaryPorts (sourceView sub) d clocks j si so pi po;
  correspondence_cycle : forall i s f u o,
    domain i s -> SubIso (sourceDesign sub) d j r s f ->
    PortsEqual si pi i (transferInputs si pi i) -> sourceCycle sub i s u o ->
    exists v y, IsolatedCycle d clocks j (transferInputs si pi i) f v y /\
      PortsEqual so po o y /\ SubIso (sourceDesign sub) d j r (trsT s u) (trsT f v)
}.

Theorem projected_correspondence d clocks j domain si so :
  TableIso (projectRoot d j) d identityRenaming j ->
  BoundaryPorts (Projection d clocks j) d clocks j si so si so ->
  SubDesignCorrespondence (ProjectedSource d clocks j) d clocks j identityRenaming domain si so si so.
Proof.
  intros T B. assert (Schema : StateSchema (projectRoot d j) d
    (rootInstance (projectRoot d j)) j identityRenaming) by (split; [reflexivity|exact T]).
  constructor; [exact Schema|exact B|]. intros i s f u o _ Iso _ Run.
  apply (proj1 (SubIso_identity _ _ _ _ _ Schema)) in Iso. subst f.
  exists u,o. split.
  - unfold transferInputs. destruct (list_eq_dec _ _ _); [|contradiction].
    destruct (list_eq_dec _ _ _); [exact Run|contradiction].
  - split; [apply same_port_values; exact (names_outputs _ _ _ _ _ _ _ _ B)|].
    apply (proj2 (SubIso_identity _ _ _ _ _ Schema)). reflexivity.
Qed.

Theorem checked_projected_correspondence d clocks j domain si so fuel :
  checkTableIso (projectRoot d j) d identityRenaming fuel j = true ->
  BoundaryPorts (Projection d clocks j) d clocks j si so si so ->
  SubDesignCorrespondence (ProjectedSource d clocks j) d clocks j identityRenaming domain si so si so.
Proof.
  intros T B. apply projected_correspondence; [|exact B].
  exact (checkTableIso_sound _ _ _ _ _ T).
Qed.

Lemma finite_design_cycle rt n h i s u o :
  concreteMaskedCycleRun rt n h i s = Done (u,o) ->
  sourceCycle (StandaloneSource rt n h) i s u o.
Proof. exact (fun R => R). Qed.

Theorem imported_correspondence rt d clocks j r (domain : HMap -> HMap -> Prop) si so pi po n h :
  StateSchema (concrete_design rt) d (rootInstance (concrete_design rt)) j r ->
  BoundaryPorts (Standalone rt) d clocks j si so pi po ->
  (forall i s, domain i s -> exists u o v y,
    concreteMaskedCycleRun rt n h i s = Done (u,o) /\
    IsolatedCycle d clocks j (transferInputs si pi i) (projectState r s) v y /\
    PortsEqual so po o y /\ projectState r (trsT s u) = trsT (projectState r s) v) ->
  SubDesignCorrespondence (StandaloneSource rt n h) d clocks j r domain si so pi po.
Proof.
  intros T B Check. constructor; [exact T|exact B|].
  intros i s f u o D [_ <-] _ Run.
  destruct (Check i s D) as [x [z [v [y [C [R [O S]]]]]]].
  change (concreteMaskedCycleRun rt n h i s = Done (u,o)) in Run.
  assert (x=u /\ z=o) as [-> ->] by (split; congruence).
  exists v,y. split; [exact R|]. split; [exact O|now split].
Qed.

Record Implementation := {
  sub_rt : ConcreteCycleRuntime;
  sub_rounds : nat; sub_height : nat;
  input_type : Type; state_type : Type;
  input_format : StructuredState input_type;
  state_format : StructuredState state_type;
  pre_child : input_type -> state_type -> Prop;
  renaming : StateRenaming;
  local_inputs : list PortDescriptor; local_outputs : list PortDescriptor
}.
Definition childDomain a := @Decodes _ _ (input_format a) (state_format a) (pre_child a).
Definition childIso d j a := SubIso (concrete_design (sub_rt a)) d j (renaming a).
Definition localInput a c := transferInputs (mtrs_inputs (imported_mtrs c)) (local_inputs a).
Definition CertifiedAt d clocks j c a :=
  (forall i s, childDomain a i s ->
    concreteMaskedCycleRun (sub_rt a) (sub_rounds a) (sub_height a) i s = Done (mtrs_func (imported_mtrs c) i s)) /\
  SubDesignCorrespondence (StandaloneSource (sub_rt a) (sub_rounds a) (sub_height a)) d clocks j (renaming a) (childDomain a)
    (mtrs_inputs (imported_mtrs c)) (mtrs_outputs (imported_mtrs c))
    (local_inputs a) (local_outputs a).

Theorem certified_replacement d clocks j c a i s f :
  CertifiedAt d clocks j c a -> childDomain a i s -> childIso d j a s f ->
  PortsEqual (mtrs_inputs (imported_mtrs c)) (local_inputs a) i (localInput a c i) ->
  exists v y, IsolatedCycle d clocks j (localInput a c i) f v y /\
    PortsEqual (mtrs_outputs (imported_mtrs c)) (local_outputs a)
      (snd (mtrs_func (imported_mtrs c) i s)) y /\
    childIso d j a (trsT s (fst (mtrs_func (imported_mtrs c) i s))) (trsT f v).
Proof.
  intros [Runs [_ _ Match]] D State Inputs.
  pose proof (Runs i s D) as Run.
  apply (Match i s f _ _ D State Inputs).
  destruct (mtrs_func (imported_mtrs c) i s). exact Run.
Qed.

Theorem correspondence_updateFits sub d clocks j r domain si so pi po i s f u o :
  SubDesignCorrespondence sub d clocks j r domain si so pi po ->
  domain i s -> SubIso (sourceDesign sub) d j r s f ->
  PortsEqual si pi i (transferInputs si pi i) -> sourceCycle sub i s u o ->
  exists v y, IsolatedCycle d clocks j (transferInputs si pi i) f v y /\
    UpdateFits d emptyEtrs j v /\ PortsEqual so po o y /\
    SubIso (sourceDesign sub) d j r (trsT s u) (trsT f v).
Proof.
  intros [_ _ Match] D S I R. destruct (Match i s f u o D S I R) as [v [y [C [O T]]]].
  exists v,y. split; [exact C|]. split.
  - now apply (IsolatedCycle_updateFits d clocks j (transferInputs si pi i) f v y).
  - auto.
Qed.

Theorem certified_replacement_updateFits d clocks j c a i s f :
  CertifiedAt d clocks j c a -> childDomain a i s -> childIso d j a s f ->
  PortsEqual (mtrs_inputs (imported_mtrs c)) (local_inputs a) i (localInput a c i) ->
  exists v y, IsolatedCycle d clocks j (localInput a c i) f v y /\
    UpdateFits d emptyEtrs j v /\
    PortsEqual (mtrs_outputs (imported_mtrs c)) (local_outputs a)
      (snd (mtrs_func (imported_mtrs c) i s)) y /\
    childIso d j a (trsT s (fst (mtrs_func (imported_mtrs c) i s))) (trsT f v).
Proof.
  intros C D S I. destruct (certified_replacement d clocks j c a i s f C D S I)
    as [v [y [R [O T]]]]. exists v,y. split; [exact R|]. split.
  - exact (IsolatedCycle_updateFits d clocks j (localInput a c i) f v y R).
  - auto.
Qed.
