From Stdlib Require Import List.
From Cyclith.Runtime Require Export Composition.Correspondence.
Import ListNotations.

Definition Architecture := InstanceId -> Implementation.
Definition CertifiedCut rt (spec : Architecture) := Interfaces rt /\
  (forall j c, concrete_imports rt j = Some c ->
    CertifiedAt (concrete_design rt) (concrete_clocks rt) j c (spec j)).
Definition SlotIso rt (spec : Architecture) j :=
  childIso (concrete_design rt) j (spec j).

Definition MaskedDesignCycle rt i s u o :=
  exists n h, concreteMaskedCycleRun rt n h i s = Done (u,o).

(* A delivery carries the actual opaque update and an isolated replay of
   the flat subtree. It never assumes a parent transition or its result. *)
Definition CutDelivery rt spec h gated j bo fo bs fs :=
  exists c i,
    concrete_imports rt j = Some c /\ treeData bs = bo /\
    childDomain (spec j) i bo /\ SlotIso rt spec j bo fo /\
    PortsEqual (mtrs_inputs (imported_mtrs c)) (local_inputs (spec j))
      i (localInput (spec j) c i) /\
    externalUpdate (concrete_design rt) (concrete_clocks rt)
      (concrete_imports rt) h gated j =
      Some (Done (fst (mtrs_func (imported_mtrs c) i bo))) /\
    (forall n k u, edgeTree (concrete_design rt) (fun _ => None)
      n k j fs = Done u -> exists y,
      IsolatedCycle (concrete_design rt) (concrete_clocks rt) j
        (localInput (spec j) c i) fo u y).
