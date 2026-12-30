From Stdlib Require Import List.
From Cyclith.Runtime Require Export Composition.CutEdge.
Import ListNotations.

Definition ParentIso rt spec b f :=
  FlopsFit (concrete_design rt) (rtStates rt)
    (rootInstance (concrete_design rt)) b /\
  FlopsFit (concrete_design rt) emptyEtrs (rootInstance (concrete_design rt)) f /\
  CutRel (concrete_design rt) (cutMask rt) (SlotIso rt spec)
    (rootInstance (concrete_design rt)) b f.

(* The boxed settlement is constructed, not postulated as cycle success.
   The conditional clause permits arbitrary successful flat settlements,
   including different finite budgets and activation heights. *)
Definition CausalCut rt spec i b f := exists nb hb gated,
  maskedSettle (concrete_design rt) (concrete_clocks rt) (concrete_imports rt)
    nb hb i b = Done gated /\
  (forall j result u, externalUpdate (concrete_design rt) (concrete_clocks rt)
    (concrete_imports rt) hb gated j = Some result -> result = Done u ->
    exists valid, rtStates rt j = Some valid /\ boundary_patch valid u) /\
  cutMask rt (rootInstance (concrete_design rt)) = false /\
  (forall nf hf flat,
    maskedSettle (concrete_design rt) (concrete_clocks rt) (fun _ => None)
      nf hf i f = Done flat ->
    CutFrame (concrete_design rt) (cutMask rt)
      (CutDelivery rt spec hb gated) hb hf
      (rootInstance (concrete_design rt)) b f gated flat).


Inductive Cycles rt : HMap -> list (HMap * HMap) -> HMap -> Prop :=
| cycles_nil s : Cycles rt s [] s
| cycles_cons s i o u rest last : MaskedDesignCycle rt i s u o ->
    Cycles rt (trsT s u) rest last -> Cycles rt s ((i,o)::rest) last.

Inductive TraceChecks rt spec : HMap -> HMap -> list (HMap * HMap * HMap) ->
    HMap -> HMap -> Prop :=
| trace_nil b f : TraceChecks rt spec b f [] b f
| trace_step b f i y o v u rest lastB lastF :
    CausalCut rt spec i b f -> MaskedDesignCycle rt i b v y ->
    MaskedDesignCycle (inlineVersion rt) i f u o ->
    TraceChecks rt spec (trsT b v) (trsT f u) rest lastB lastF ->
    TraceChecks rt spec b f ((i,y,o)::rest) lastB lastF.
