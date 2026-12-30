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

Inductive CutFrame (d : TypedDesign) (cut : InstanceId -> bool)
    (P : InstanceId -> HMap -> HMap -> HMap -> HMap -> Prop) :
    InstanceId -> HMap -> HMap -> HMap -> HMap -> Prop :=
| FrameOpaque : forall j bo fo bs fs,
    cut j = true -> P j bo fo bs fs -> CutFrame d cut P j bo fo bs fs
| FrameInline : forall j bo fo bs fs occurrence,
    cut j = false -> variables bo = variables fo -> variables bs = variables fs ->
    entry d j = Some occurrence ->
    (forall k, In k (selected_children occurrence) ->
      exists bo' fo' bs' fs', child bo k = Some bo' /\ child fo k = Some fo' /\
        child bs k = Some bs' /\ child fs k = Some fs' /\
        CutFrame d cut P k bo' fo' bs' fs') ->
    CutFrame d cut P j bo fo bs fs.
