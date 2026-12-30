From Stdlib Require Import List String FMapPositive.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Core.Layout.
Require Export Cyclith.Runtime.Edge.EdgePhaseBase.
Require Export Cyclith.Runtime.Core.ModuleTrs.
Require Import Cyclith.Check.Check.
Require Import Cyclith.Runtime.Comb.CombSettling.
Require Import Cyclith.Runtime.Comb.ConcreteCombBase.
Require Import Cyclith.Runtime.Comb.ExternalComb.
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

Definition SameMTrs (a b : MTrs) :=
  mtrs_inputs a = mtrs_inputs b /\ mtrs_outputs a = mtrs_outputs b /\
  forall i s, mtrs_func a i s = mtrs_func b i s.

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
Definition concreteInitial rt i s := initialCycle (concrete_design rt)
  (concrete_clocks rt) (checkedRecognizers (importedChecks (concrete_imports rt))) i s.

Definition externalOccurrence j (driver : LocatedDriver) :=
  match driver_body driver with
  | ExternalDriver _ child => sameInstance child j
  | _ => false end.

Theorem concreteInitial_sound rt i s initial :
  concreteInitial rt i s = Done initial ->
  CycleStateFit (concrete_design rt) (concrete_clocks rt)
    (checkedStates (importedChecks (concrete_imports rt))) i initial /\
  TreeFitsEtrs (concrete_design rt)
    (checkedStates (importedChecks (concrete_imports rt)))
    (rootInstance (concrete_design rt)) initial.
Proof. apply initialCycle_sound. Qed.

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
