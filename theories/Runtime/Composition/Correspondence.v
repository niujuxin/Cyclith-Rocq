From Stdlib Require Import List String FMapPositive.
From Cyclith Require Import IR.IR.
From Cyclith.Runtime Require Export Composition.Retiming Composition.SubIso
  Composition.IsolatedSubtree Composition.PortWiring.
Import ListNotations.

(* One source may be independently elaborated, or it may be a view of a
   selected occurrence in situ. Re-rooting a view does not falsely assert
   that the occurrence's original parent pointer has disappeared. *)
Inductive SubSource :=
| Standalone (rt : ConcreteCycleRuntime)
| Projection (d : TypedDesign) (clocks : list SymbolId) (j : InstanceId).
Definition sourceDesign sub := match sub with
  | Standalone rt => concrete_design rt | Projection d _ j => projectRoot d j end.
Definition sourceClocks sub := match sub with
  | Standalone rt => concrete_clocks rt | Projection _ clocks _ => clocks end.
Definition sourceCycle sub := match sub with
  | Standalone rt => DesignCycle rt | Projection d clocks j => IsolatedCycle d clocks j end.

Record BoundaryPorts sub d clocks j si so pi po : Prop := {
  source_inputs : describePorts (sourceDesign sub) (dataInputs (sourceDesign sub)
    (sourceClocks sub) (rootInstance (sourceDesign sub))) = Done si;
  source_outputs : describePorts (sourceDesign sub) (dataOutputs (sourceDesign sub)
    (rootInstance (sourceDesign sub))) = Done so;
  target_inputs : describePorts d (dataInputs d clocks j) = Done pi;
  target_outputs : describePorts d (dataOutputs d j) = Done po;
  names_inputs : PortNamesMatch si pi;
  names_outputs : PortNamesMatch so po
}.

(* The parent supplies a canonical tuple, not arbitrary extra locals that
   happen to agree on the input pins. An identity view keeps its raw map. *)
Definition transferInputs (si pi : list PortDescriptor) (i : HMap) :=
  if list_eq_dec symbol_id_eq_dec (map port_desc_symbol si) (map port_desc_symbol pi)
  then if list_eq_dec string_dec (map port_desc_name si) (map port_desc_name pi)
       then i else rekeyInputs si pi i
  else rekeyInputs si pi i.

Record SubDesignCorrespondence sub d clocks j r (domain : HMap -> HMap -> Prop)
    si so pi po : Prop := {
  correspondence_schema : StateSchema (sourceDesign sub) d (rootInstance (sourceDesign sub)) j r;
  correspondence_ports : BoundaryPorts sub d clocks j si so pi po;
  correspondence_cycle : forall i s f u o,
    domain i s -> SubIso (sourceDesign sub) d j r s f ->
    PortsEqual si pi i (transferInputs si pi i) -> sourceCycle sub i s u o ->
    exists v y, IsolatedCycle d clocks j (transferInputs si pi i) f v y /\
      PortsEqual so po o y /\ SubIso (sourceDesign sub) d j r (trsT s u) (trsT f v)
}.

Lemma same_port_values ports t : PortNamesMatch ports ports -> PortsEqual ports ports t t.
Proof.
  intro N. split; [exact N|]. destruct N as [N _].
  intros p q P Q E. assert (p=q).
  { clear t. induction ports as [|r ps IH]; [contradiction|].
    inversion N as [|? ? A B]; subst. destruct P as [<-|P], Q as [<-|Q]; auto.
    - exfalso. apply A. rewrite E. now apply in_map.
    - exfalso. apply A. rewrite <- E. now apply in_map. }
  now subst q.
Qed.

Theorem projected_correspondence d clocks j domain si so :
  TableIso (projectRoot d j) d identityRenaming j ->
  BoundaryPorts (Projection d clocks j) d clocks j si so si so ->
  SubDesignCorrespondence (Projection d clocks j) d clocks j identityRenaming domain si so si so.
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

Lemma finite_design_cycle rt n h i s u o : concreteCycleRun rt n h i s = Done (u,o) ->
  DesignCycle rt i s u o.
Proof.
  intro H. destruct (concreteCycleRun_stages _ _ _ _ _ _ _ H)
    as [ins [ports [t [I [P [S _]]]]]].
  pose proof (concreteSettle_sound _ _ _ _ _ _ S) as C.
  pose proof (concreteSettled_fits _ _ _ _ C) as T.
  exists ins,ports,t. split; [exact I|]. split; [exact P|]. split; [exact C|].
  split; [exact T|]. exists h.
  apply (proj2 (concreteCycleRun_isolated _ _ _ _ _ _ _ _ _ I P S T)). now symmetry.
Qed.

(* A pointwise construction rule. The comparison is universal over the
   decoded domain, and uses neither the child's package nor the parent run. *)
Theorem imported_correspondence rt d clocks j r (domain : HMap -> HMap -> Prop) si so pi po n h :
  StateSchema (concrete_design rt) d (rootInstance (concrete_design rt)) j r ->
  BoundaryPorts (Standalone rt) d clocks j si so pi po ->
  (forall i s, domain i s -> exists u o v y,
    concreteCycleRun rt n h i s = Done (u,o) /\
    IsolatedCycle d clocks j (transferInputs si pi i) (projectState r s) v y /\
    PortsEqual so po o y /\ projectState r (trsT s u) = trsT (projectState r s) v) ->
  SubDesignCorrespondence (Standalone rt) d clocks j r domain si so pi po.
Proof.
  intros T B Check. constructor; [exact T|exact B|].
  intros i s f u o D [_ <-] _ Run. destruct (Check _ _ D) as [x [z [v [y [C [F [O S]]]]]]].
  destruct (DesignCycle_deterministic _ _ _ _ _ _ _ Run (finite_design_cycle _ _ _ _ _ _ _ C))
    as [-> ->]. exists v,y. split; [exact F|].
  split; [exact O|now split].
Qed.

(* The existential types of the callee's codecs are local to its instance.
   The architecture fixes this witness once for the whole trace. *)
Record Implementation := {
  sub_rt : ConcreteCycleRuntime;
  input_type : Type; state_type : Type;
  input_format : StructuredState input_type; state_format : StructuredState state_type;
  pre_child : input_type -> state_type -> Prop;
  renaming : StateRenaming;
  local_inputs : list PortDescriptor; local_outputs : list PortDescriptor
}.
Definition childDomain a := @Decodes _ _ (input_format a) (state_format a) (pre_child a).
Definition childIso d j a := SubIso (concrete_design (sub_rt a)) d j (renaming a).
Definition localInput a c := transferInputs (mtrs_inputs (imported_mtrs c)) (local_inputs a).
Definition CertifiedAt d clocks j c a :=
  @MTrsOf _ _ (input_format a) (state_format a) (pre_child a) (sub_rt a) (imported_mtrs c) /\
  SubDesignCorrespondence (Standalone (sub_rt a)) d clocks j (renaming a) (childDomain a)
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
  intros [[_ [_ [_ [_ Runs]]] ] [_ _ Match]] D State Inputs.
  destruct (Runs _ _ D) as [u [o [_ [Cycle [_ [_ [O [U _]]]]]]]].
  rewrite O,U. exact (Match _ _ _ _ _ D State Inputs Cycle).
Qed.
