From Stdlib Require Import FMapPositive.
Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits
  Cyclith.Activation.Exec.Value
  Cyclith.Activation.Exec.HMap
  Cyclith.Activation.Exec.Operands.
Require Import Cyclith.Activation.Spec.Operands
  Cyclith.Activation.Spec.Address.
Import ListNotations.

Definition Runner := Function -> Env -> Result Exit.
Definition invoke d (body : Runner) fn vs :=
  take f <- require (table_lookup function_id_eq_dec fn (function_table d));
  match function_lifetime f with
  | StaticLifetime => Invalid
  | AutomaticLifetime =>
      if Nat.eqb (List.length (formals f)) (List.length vs) then
        take out <- body f (frame (formals f) vs); finishCall f out
      else Invalid end.

Definition Writes := list (Address * Value).
Definition forgetLocal e i := Build_Env (own e) (PositiveMap.remove (symbolKey i) (locals e)).
