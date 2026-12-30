From Stdlib Require Import List.
Require Import Cyclith.IR.IR.
Import ListNotations.

(* A flat child view retains every table and changes only the root set. *)
Definition projectRoot (d : TypedDesign) (j : InstanceId) : TypedDesign :=
  {| type_table := type_table d;
     field_table := field_table d;
     symbol_table := symbol_table d;
     scope_table := scope_table d;
     definition_table := definition_table d;
     function_table := function_table d;
     package_table := package_table d;
     process_table := process_table d;
     port_table := port_table d;
     instance_table := instance_table d;
     design_roots := {| ne_head := j; ne_tail := [] |} |}.
