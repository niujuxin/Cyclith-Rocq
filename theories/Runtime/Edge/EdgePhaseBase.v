From Stdlib Require Import List FMapPositive Bool String.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Exec.Value.
Require Import Cyclith.Activation.Exec.Operands.
Require Import Cyclith.Activation.Spec.Operands.
Require Import Cyclith.Check.Drivers.
Require Export Cyclith.Runtime.Core.InitialBase.
Require Import Cyclith.Activation.Proofs.Operands.
Import ListNotations.

Definition projectValues (allowed : SymbolId -> bool) (e : Env) : HMap :=
  Node (fold_right (fun kv acc =>
    if allowed (symbolOfKey (fst kv)) then PositiveMap.add (fst kv) (snd kv) acc else acc)
    (PositiveMap.empty Value) (PositiveMap.elements (own e))) (PositiveMap.empty HMap).

Definition localEdges d owner := map snd (filter
  (fun row => sameInstance owner (process_owner (snd row))) (edgeRows d)).

Record PortDescriptor := {
  port_desc_name : string;
  port_desc_layout : Layout;
  port_desc_symbol : SymbolId
}.

Definition extractOutput (p : PortDescriptor) (settled : HMap) : Result Value :=
  take v <- fetch (PositiveMap.find (symbolKey (port_desc_symbol p)) (variables settled));
  checked (port_desc_layout p) v.

Definition assembleOutputs (ports : list PortDescriptor) (values : list Value) : OutputsState :=
  fold_left (fun out pair =>
    save out (bind (enter out) (InstanceSlot (port_desc_symbol (fst pair))) (snd pair)))
    (combine ports values) emptyTree.

Definition extractOutputs (ports : list PortDescriptor) (settled : HMap) : Result OutputsState :=
  take values <- aggregate (map (fun p => extractOutput p settled) ports);
  Done (assembleOutputs ports values).
