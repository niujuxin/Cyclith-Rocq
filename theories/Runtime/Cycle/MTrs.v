From Stdlib Require Import List String FMapPositive.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Core.Layout.
Require Export Cyclith.Runtime.Edge.EdgePhase.
Require Import Cyclith.Runtime.Edge.EdgeCorrectness.
Require Export Cyclith.Runtime.Core.ModuleTrs.
Require Import Cyclith.Runtime.Comb.CombSettling.
Require Import Cyclith.Check.Check.
Require Import Cyclith.Runtime.Comb.ExternalComb.
Require Import Cyclith.Runtime.Comb.ConcreteComb.
Require Import Cyclith.Runtime.Comb.CombOutputCompleteness.
Import ListNotations.

Class StructuredState (A : Type) := {
  decodeState : HMap -> option A;
  encodeState : A -> HMap;
  decode_encode : forall a, decodeState (encodeState a) = Some a
}.
Definition format {A} `{StructuredState A} := decodeState.

#[global] Instance rawStructuredState : StructuredState HMap :=
  {| decodeState := @Some HMap; encodeState := fun x => x;
     decode_encode := fun _ => eq_refl |}.

Record MTrs := {
  mtrs_inputs : list PortDescriptor;
  mtrs_outputs : list PortDescriptor;
  mtrs_func : CycleFunction
}.

(* Finite execution alone does not certify a design. *)
Definition combPortOf (p : PortDescriptor) : CombPort :=
  Build_CombPort (port_desc_name p) (port_desc_layout p) (port_desc_symbol p).
Definition combExternalOf (m : MTrs) : CombExternal :=
  Build_CombExternal (map combPortOf (mtrs_inputs m))
    (map combPortOf (mtrs_outputs m)) (mtrs_func m).

Record CycleImport := {
  imported_mtrs : MTrs;
  imported_state : CheckedBoundary
}.
Definition CycleImports := InstanceId -> option CycleImport.
Definition importedComb (imports : CycleImports) : CombExternals :=
  fun j => option_map (fun c => combExternalOf (imported_mtrs c)) (imports j).
Definition importedChecks (imports : CycleImports) : CheckedEtrs :=
  fun j => option_map imported_state (imports j).

(* Unlike StaticValid alone, this evidence fixes the domain actually supplied
   to execution. The second case also allows an explicitly declared, unused
   clock on a purely combinational design. *)
Definition CycleClocks d clocks : Prop :=
  (clocks = [] /\ demands d = []) \/
  exists root polarity,
    ClockDomain d polarity root clocks /\
    (forall u, In u (demands d) ->
      Clock.polarity u = polarity /\ Routed d polarity root clocks (pin u)) /\
    Absent clocks (clockWrites d) /\ Absent clocks (dataUses d clocks).

Record ConcreteCycleRuntime := {
  concrete_design : TypedDesign;
  concrete_static_valid : StaticValid concrete_design;
  concrete_clocks : list SymbolId;
  concrete_clock_domain : CycleClocks concrete_design concrete_clocks;
  concrete_imports : CycleImports
}.

Definition describePorts d (rows : list (PortId * PortDecl))
    : Result (list PortDescriptor) :=
  collect (fun row => let p := snd row in
    take l <- require (shapeOf d (port_type p));
    Done (Build_PortDescriptor (port_name p) l (port_internal p))) rows.
Definition concreteInputs rt := describePorts (concrete_design rt)
  (dataInputs (concrete_design rt) (concrete_clocks rt)
    (rootInstance (concrete_design rt))).
Definition concreteOutputs rt := describePorts (concrete_design rt)
  (dataOutputs (concrete_design rt) (rootInstance (concrete_design rt))).

Lemma outputsBound_described d rows ports settled :
  (forall row, In row rows ->
    In row (dataOutputs d (rootInstance d))) ->
  describePorts d rows = Done ports -> outputsBound d settled = true ->
  OutputValuesConform ports settled.
Proof.
  unfold describePorts, OutputValuesConform.
  revert ports. induction rows as [|[id p] rows IH]; intros ports Rows D B; cbn in D.
  - inversion D; subst. intros p0 H; inversion H.
  - destruct (shapeOf d (port_type p)) as [layout|] eqn:Shape; cbn in D;
      try discriminate.
    destruct (collect
      (fun row : PortId * PortDecl =>
        let p0 := snd row in
        take l <- require (shapeOf d (port_type p0));
        Done (Build_PortDescriptor (port_name p0) l (port_internal p0))) rows)
      as [tail| | | |] eqn:Tail; cbn in D; try discriminate.
    inversion D; subst ports. intros q [<-|InQ].
    + pose proof (Rows (id,p) (or_introl eq_refl)) as Row.
      unfold dataOutputs in Row. apply filter_In in Row as [Row Active].
      unfold outputsBound in B. rewrite forallb_forall in B.
      specialize (B (id,p) Row). cbn in B, Active. unfold rootInstance in Active.
      destruct (instance_id_eq_dec (port_owner p) (ne_head (design_roots d)))
        as [Owner|NotRoot]; [|discriminate].
      destruct (port_direction p); [discriminate|].
      change (match lookup (enter settled) (InstanceSlot (port_internal p)) with
        | None => false
        | Some v => match shapeOf d (port_type p) with
          | None => false | Some l => conforms l v end end = true) in B.
      destruct (lookup (enter settled) (InstanceSlot (port_internal p))) as [v|]
        eqn:Lookup; [|discriminate].
      rewrite Shape in B. cbn in B.
      exists v. split; [exact Lookup|exact B].
    + eapply IH; [intros row InRow; apply Rows; now right|reflexivity|exact B|exact InQ].
Qed.

Theorem concreteOutputs_bound rt settled ports :
  concreteOutputs rt = Done ports -> outputsBound (concrete_design rt) settled = true ->
  OutputValuesConform ports settled.
Proof. unfold concreteOutputs. apply outputsBound_described. auto. Qed.
Definition concreteInitial rt i s := initialCycle (concrete_design rt)
  (concrete_clocks rt) (checkedRecognizers (importedChecks (concrete_imports rt))) i s.
Definition concreteSettle rt n height i s :=
  runTypedDesign (concrete_design rt) (concrete_clocks rt)
    (importedComb (concrete_imports rt)) n height (concreteInitial rt i s).

(* Locate the same opaque boundary used by concrete settling. Its path is
   relative to the root snapshot; nested opaque descendants are suppressed
   by enumerateDrivers. No caller-supplied edge hook can substitute a patch. *)
Definition externalOccurrence j (driver : LocatedDriver) :=
  match driver_body driver with
  | ExternalDriver _ child => sameInstance child j
  | _ => false end.
Definition concreteExternal rt height settled j : option (Result FlopsUpdate) :=
  let d := concrete_design rt in
  let etrs := importedComb (concrete_imports rt) in
  match etrs j with
  | None => None
  | Some _ => Some (
      match find (externalOccurrence j)
        (enumerateDrivers d (concrete_clocks rt) (selectedExternal etrs)) with
      | Some driver => match driver_body driver with
          | ExternalDriver parent child =>
              take result <- externalCall d (concrete_clocks rt) etrs height
                parent child (driver_path driver) settled;
              Done (fst result)
          | _ => Invalid end
      | None => Invalid end)
  end.

Definition concreteCycleRun rt n height i s : Result (FlopsUpdate * OutputsState) :=
  take ignored <- concreteInputs rt;
  take ports <- concreteOutputs rt;
  take settled <- concreteSettle rt n height i s;
  EdgePhase (concrete_design rt) (concreteExternal rt height settled) height ports settled.

Theorem concreteInitial_sound rt i s initial :
  concreteInitial rt i s = Done initial ->
  CycleStateFit (concrete_design rt) (concrete_clocks rt)
    (checkedStates (importedChecks (concrete_imports rt))) i initial /\
  TreeFitsEtrs (concrete_design rt)
    (checkedStates (importedChecks (concrete_imports rt)))
    (rootInstance (concrete_design rt)) initial.
Proof. apply initialCycle_sound. Qed.

Theorem concreteSettle_initial rt n height i s settled :
  concreteSettle rt n height i s = Done settled ->
  exists initial, concreteInitial rt i s = Done initial /\
    CycleStateFit (concrete_design rt) (concrete_clocks rt)
      (checkedStates (importedChecks (concrete_imports rt))) i initial /\
    TreeFitsEtrs (concrete_design rt)
      (checkedStates (importedChecks (concrete_imports rt)))
      (rootInstance (concrete_design rt)) initial.
Proof.
  unfold concreteSettle, runTypedDesign. rewrite runConcrete_entry_equivalent.
  destruct (uniqueInputTargets (concrete_design rt)),
    (uniqueActivePortInternals (concrete_design rt)); cbn; try discriminate.
  unfold settleConcrete.
  destruct (concreteInitial rt i s) as [initial| | | |] eqn:E;
    cbn; try discriminate.
  intro. exists initial. split; [reflexivity|]. now apply concreteInitial_sound in E.
Qed.

Theorem concreteSettled_outputs_complete rt i s settled ports :
  CombSettled (typedDesignRuntime (concrete_design rt) (concrete_clocks rt)
    (importedComb (concrete_imports rt)) (concreteInitial rt i s)) settled ->
  concreteOutputs rt = Done ports ->
  exists outputs, extractOutputs ports settled = Done outputs.
Proof.
  intros [initial [_ [_ Bound]]] P. eapply extractOutputs_complete.
  eapply concreteOutputs_bound; eauto.
Qed.

Theorem concreteSettle_sound rt n height i s settled :
  concreteSettle rt n height i s = Done settled ->
  CombSettled (typedDesignRuntime (concrete_design rt) (concrete_clocks rt)
    (importedComb (concrete_imports rt)) (concreteInitial rt i s)) settled.
Proof.
  unfold concreteSettle, runTypedDesign, typedDesignRuntime.
  intro S. eapply settle_sound with (n := n) (height := height). exact S.
Qed.

Theorem concreteSettle_outputs_complete rt n height i s settled ports :
  concreteSettle rt n height i s = Done settled ->
  concreteOutputs rt = Done ports ->
  exists outputs, extractOutputs ports settled = Done outputs.
Proof.
  intros S P. exact (concreteSettled_outputs_complete rt i s settled ports
    (concreteSettle_sound rt n height i s settled S) P).
Qed.

Theorem concreteExternal_domain rt height settled j :
  (exists result, concreteExternal rt height settled j = Some result) <->
  (exists child, concrete_imports rt j = Some child).
Proof.
  unfold concreteExternal, importedComb.
  destruct (concrete_imports rt j); cbn; split; intros; try eauto;
    destruct H as [? H]; discriminate.
Qed.

Theorem concreteCycleRun_stages rt n height i s u o :
  concreteCycleRun rt n height i s = Done (u,o) ->
  exists inputs ports settled,
    concreteInputs rt = Done inputs /\ concreteOutputs rt = Done ports /\
    concreteSettle rt n height i s = Done settled /\
    EdgePhase (concrete_design rt) (concreteExternal rt height settled)
      height ports settled = Done (u,o) /\
    extractOutputs ports settled = Done o.
Proof.
  unfold concreteCycleRun.
  destruct (concreteInputs rt) as [inputs| | | |] eqn:I; cbn; try discriminate.
  destruct (concreteOutputs rt) as [ports| | | |] eqn:P; cbn; try discriminate.
  destruct (concreteSettle rt n height i s) as [settled| | | |] eqn:S;
    cbn; try discriminate.
  intro E. exists inputs, ports, settled. repeat split; auto.
  - exact (EdgePhase_outputs_settled _ _ _ _ _ _ _ E).
Qed.

(* The finite cycle uses precisely the opaque cut carried by its imports. *)
Theorem concreteCycleRun_isolated rt n height i s inputs ports settled result :
  concreteInputs rt = Done inputs -> concreteOutputs rt = Done ports ->
  concreteSettle rt n height i s = Done settled ->
  TreeFitsEtrs (concrete_design rt) (checkedStates (importedChecks (concrete_imports rt)))
    (rootInstance (concrete_design rt)) settled ->
  (IsolatedEdgePhase (concrete_design rt) (concreteExternal rt height settled)
    (localEdges (concrete_design rt)) height ports settled result <->
    result = concreteCycleRun rt n height i s).
Proof.
  intros I P S F. unfold concreteCycleRun. rewrite I,P,S. cbn [next].
  apply (EdgePhase_isolated_exact _ (concrete_static_valid rt) _ _
    (fun _ => Sorting.Permutation.Permutation_refl _)).
  eapply TreeFitsEtrs_EdgeReachFits; [|exact F]. intros j E.
  unfold checkedStates,importedChecks. destruct (concrete_imports rt j) as [box|] eqn:B; [|reflexivity].
  destruct (proj2 (concreteExternal_domain rt height settled j) (ex_intro _ box B)) as [u U].
  congruence.
Qed.

(* Executable reference for the concrete path. Invalid design interfaces are
   reported before packaging. Decode/execution failures retain the required
   total-function fallback; inspect concreteCycleRun for the exact error. *)
Definition concreteMTrs_rep_n {Inputs Flops : Type}
    `{SI : StructuredState Inputs} `{SF : StructuredState Flops}
    (rt : ConcreteCycleRuntime) n height : Result MTrs :=
  take inputs <- concreteInputs rt;
  take outputs <- concreteOutputs rt;
  Done {| mtrs_inputs := inputs; mtrs_outputs := outputs;
    mtrs_func := fun i s =>
      match @decodeState Inputs SI i, @decodeState Flops SF s with
      | Some _, Some _ => match concreteCycleRun rt n height i s with
          | Done result => result | _ => (emptyTree,emptyTree) end
      | _, _ => (emptyTree,emptyTree) end |}.


Definition defaultPre {I F : Type} : I -> F -> Prop := fun _ _ => True.

Definition PortNamesMatch (a b : list PortDescriptor) :=
  NoDup (map port_desc_name a) /\ NoDup (map port_desc_name b) /\
  forall name layout,
    (exists p, In p a /\ port_desc_name p = name /\ port_desc_layout p = layout) <->
    (exists p, In p b /\ port_desc_name p = name /\ port_desc_layout p = layout).

Definition PortsEqual (a b : list PortDescriptor) (x y : HMap) :=
  PortNamesMatch a b /\ forall p q,
    In p a -> In q b -> port_desc_name p = port_desc_name q ->
    PositiveMap.find (symbolKey (port_desc_symbol p)) (variables x) =
    PositiveMap.find (symbolKey (port_desc_symbol q)) (variables y).

(* State identity and local design behavior have separate proof duties.
   The state witness is persistent across cycles, not chosen per update. *)
Record StateRenaming := {
  rename_instance : InstanceId -> InstanceId;
  unrename_instance : InstanceId -> InstanceId;
  instance_roundtrip : forall i, unrename_instance (rename_instance i) = i;
  instance_surjective : forall i, rename_instance (unrename_instance i) = i;
  rename_symbol : SymbolId -> SymbolId;
  unrename_symbol : SymbolId -> SymbolId;
  symbol_roundtrip : forall s, unrename_symbol (rename_symbol s) = s;
  symbol_surjective : forall s, rename_symbol (unrename_symbol s) = s
}.

Definition identityRenaming : StateRenaming :=
  {| rename_instance := fun i => i; unrename_instance := fun i => i;
     instance_roundtrip := fun _ => eq_refl; instance_surjective := fun _ => eq_refl;
     rename_symbol := fun s => s; unrename_symbol := fun s => s;
     symbol_roundtrip := fun _ => eq_refl; symbol_surjective := fun _ => eq_refl |}.

(* Import Runtime.Composition.Composition for the table-backed state map, local
   correspondence and parent-level cut replacement theorems. *)
