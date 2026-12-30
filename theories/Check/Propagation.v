Require Export Cyclith.Check.Diagnostic.

(* Temporary placeholders: Slang v9.1's IEEE 1800-2023 §§11.6-11.8 elaboration
   of bit-width propagation, signedness propagation, and CPropagated/CImplicit
   placement is temporarily trusted and deferred to a separate branch. *)

(* TODO(WFPropagation): Validate IEEE 1800-2023 §§11.6-11.7 context-determined
   vs. self-determined bit-width propagation instead of returning True. *)
Definition WFWidthPropagation (d : TypedDesign) : Prop := True.

(* TODO(WFPropagation): Validate IEEE 1800-2023 §11.8 signedness propagation
   and CPropagated vs. CImplicit placement instead of returning True. *)
Definition WFSignednessPropagation (d : TypedDesign) : Prop := True.

Definition WFPropagation (d : TypedDesign) : Prop :=
  WFWidthPropagation d /\ WFSignednessPropagation d.

(* TODO(WFPropagation): Replace with a reflective bottom-up raw self-determined
   synthesis and top-down context validation checker returning structured diagnostics. *)
Definition checkPropagation (d : TypedDesign) : Verdict := Ok.

Theorem checkPropagation_sound d : checkPropagation d = Ok -> WFPropagation d.
Proof. intros _. exact (conj I I). Qed.
