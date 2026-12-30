From Stdlib Require Import List String.
Require Import Cyclith.Runtime.Comb.ExternalComb.
Require Import Cyclith.Runtime.Comb.ConcreteCombBase.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Core.Layout.
Require Import Cyclith.Activation.Exec.Operands.
Import ListNotations.
Local Open Scope string_scope.
Definition l := Packed (Build_PackedInfo 1 Unsigned DeclaredTwoState).
Definition p := Build_CombPort "data" l (SymId 0).
Example duplicate_names_rejected : uniqueNames ["data";"data"] = false.
Proof. vm_compute. reflexivity. Qed.
Example exact_name_lookup : namedPort [p] "data" = Some p.
Proof. vm_compute. reflexivity. Qed.
Example missing_name : namedPort [p] "extra" = None.
Proof. vm_compute. reflexivity. Qed.
Example independent_hard_failure :
  finishIndependent [@Missing nat; Exhausted; Unsafe; Invalid] = Invalid.
Proof. reflexivity. Qed.
Example independent_missing : finishIndependent [Done 1; Missing] = Missing.
Proof. reflexivity. Qed.
Example layout_mismatch :
  layoutSame l (Packed (Build_PackedInfo 8 Unsigned DeclaredTwoState)) = false.
Proof. vm_compute. reflexivity. Qed.
