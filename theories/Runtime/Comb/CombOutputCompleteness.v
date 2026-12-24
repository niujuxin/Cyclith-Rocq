From Stdlib Require Import List FMapPositive.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Runtime.Edge.EdgePhase.
Import ListNotations.

(* A local, executable premise for output completeness. It is stated over the
   same descriptor lookup and layout check used by [extractOutput]. *)
Definition OutputValuesConform (ports : list PortDescriptor) (settled : HMap) :=
  forall p, In p ports ->
    exists value,
      PositiveMap.find (symbolKey (port_desc_symbol p)) (variables settled) =
        Some value /\ conforms (port_desc_layout p) value = true.

Lemma extractOutput_complete p settled :
  (exists value,
      PositiveMap.find (symbolKey (port_desc_symbol p)) (variables settled) =
      Some value /\ conforms (port_desc_layout p) value = true) ->
  exists value, extractOutput p settled = Done value.
Proof.
  intros [value [Lookup Conforms]]. unfold extractOutput.
  rewrite Lookup. unfold fetch, checked. simpl.
  destruct (conforms (port_desc_layout p) value); [eexists; reflexivity|discriminate].
Qed.

Theorem extractOutputs_complete ports settled :
  OutputValuesConform ports settled ->
  exists outputs, extractOutputs ports settled = Done outputs.
Proof.
  intros H. unfold extractOutputs.
  assert (Each : Forall (fun r => exists value, r = Done value)
      (map (fun p => extractOutput p settled) ports)).
  { apply Forall_forall. intros r InR.
    apply in_map_iff in InR as [p [<- InP]].
    apply extractOutput_complete. now apply H. }
  assert (DoneMap : exists values,
      map (fun p => extractOutput p settled) ports = map Done values).
  { clear -Each. induction Each as [|r rs R Rest IH]; simpl.
    - exists []; reflexivity.
    - destruct R as [v ->]. destruct IH as [vs E]. exists (v::vs). now rewrite E. }
  destruct DoneMap as [values ->]. rewrite aggregate_done. eexists; reflexivity.
Qed.
