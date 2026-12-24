From Stdlib Require Import List.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Activation.Spec.Address.
Require Import Cyclith.Activation.Exec.Value.
Import ListNotations.

Record ScopedWrite := {
  write_path : list InstanceId; write_address : Address; write_value : Value
}.
Definition CombEffect := list ScopedWrite.
Definition scoped path a v :=
  {| write_path := path; write_address := a; write_value := v |}.
