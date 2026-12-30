From Stdlib Require Import List.
Require Import Cyclith.IR.IR.
Require Export Cyclith.Runtime.Cycle.MTrsBase Cyclith.Runtime.Core.PatchFitsBase.

Definition rtStates rt := checkedStates (importedChecks (concrete_imports rt)).

Section Certificate.
Context {Inputs Flops : Type} `{SI : StructuredState Inputs} `{SF : StructuredState Flops}.
Variable Pre : Inputs -> Flops -> Prop.

Definition Decodes i s := exists di ds,
  @decodeState Inputs SI i = Some di /\ @decodeState Flops SF s = Some ds /\ Pre di ds.
End Certificate.
