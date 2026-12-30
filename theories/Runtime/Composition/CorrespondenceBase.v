From Stdlib Require Import List String FMapPositive.
From Cyclith Require Import IR.IR.
From Cyclith.Runtime Require Export Cycle.DesignCertificateBase Comb.ExternalComb Composition.CutSchedule Composition.IsolatedSubtreeBase Composition.PortWiring.
Import ListNotations.

(* One source may be independently elaborated, or it may be a view of a
   selected occurrence in situ. Re-rooting a view does not falsely assert
   that the occurrence's original parent pointer has disappeared. *)
Inductive SubSource :=
| Standalone (rt : ConcreteCycleRuntime)
| Projection (d : TypedDesign) (clocks : list SymbolId) (j : InstanceId).
Definition sourceDesign sub := match sub with
  | Standalone rt => concrete_design rt | Projection d _ j => projectRoot d j end.
Definition sourceClocks sub := match sub with
  | Standalone rt => concrete_clocks rt | Projection _ clocks _ => clocks end.

Record BoundaryPorts sub d clocks j si so pi po : Prop := {
  source_inputs : describePorts (sourceDesign sub) (dataInputs (sourceDesign sub)
    (sourceClocks sub) (rootInstance (sourceDesign sub))) = Done si;
  source_outputs : describePorts (sourceDesign sub) (dataOutputs (sourceDesign sub)
    (rootInstance (sourceDesign sub))) = Done so;
  target_inputs : describePorts d (dataInputs d clocks j) = Done pi;
  target_outputs : describePorts d (dataOutputs d j) = Done po;
  names_inputs : PortNamesMatch si pi;
  names_outputs : PortNamesMatch so po
}.

(* The parent supplies a canonical tuple, not arbitrary extra locals that
   happen to agree on the input pins. An identity view keeps its raw map. *)
Definition transferInputs (si pi : list PortDescriptor) (i : HMap) :=
  if list_eq_dec symbol_id_eq_dec (map port_desc_symbol si) (map port_desc_symbol pi)
  then if list_eq_dec string_dec (map port_desc_name si) (map port_desc_name pi)
       then i else rekeyInputs si pi i
  else rekeyInputs si pi i.

Lemma same_port_values ports t : PortNamesMatch ports ports -> PortsEqual ports ports t t.
Proof.
  intro N. split; [exact N|]. destruct N as [N _].
  intros p q P Q E. assert (p=q).
  { clear t. induction ports as [|r ps IH]; [contradiction|].
    inversion N as [|? ? A B]; subst. destruct P as [<-|P], Q as [<-|Q]; auto.
    - exfalso. apply A. rewrite E. now apply in_map.
    - exfalso. apply A. rewrite <- E. now apply in_map. }
  now subst q.
Qed.
