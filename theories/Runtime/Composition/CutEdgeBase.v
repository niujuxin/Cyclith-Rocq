From Stdlib Require Import List.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Runtime.Composition.EdgeAssembly.
Require Import Cyclith.Runtime.Core.Patch.
Import ListNotations.

Inductive CutRel (d : TypedDesign) (cut : InstanceId -> bool)
    (R : InstanceId -> HMap -> HMap -> Prop) :
    InstanceId -> HMap -> HMap -> Prop :=
| CutOpaque : forall j boxed flat,
    cut j = true -> R j boxed flat -> CutRel d cut R j boxed flat
| CutInline : forall j boxed flat occurrence,
    cut j = false -> variables boxed = variables flat ->
    entry d j = Some occurrence ->
    (forall k, In k (selected_children occurrence) ->
      exists b f, child boxed k = Some b /\ child flat k = Some f /\
        CutRel d cut R k b f) ->
    CutRel d cut R j boxed flat.
