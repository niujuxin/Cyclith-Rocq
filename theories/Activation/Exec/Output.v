Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap Cyclith.Activation.Exec.Operands Cyclith.Activation.Exec.Eval Cyclith.Activation.Exec.Address Cyclith.Activation.Exec.Deposit Cyclith.Activation.Exec.Assignment.
Require Import Cyclith.Activation.Spec.Address.

Fixpoint runOutput d childValue ctx := match ctx with
  | ChildResult i => atType d i (Done childValue)
  | OutputConvert cv inner => castResult d cv (runOutput d childValue inner) end.

Definition captureOutput d parent run env binding childValue : Result (option (Address * Value)) :=
  match binding with
  | OutputValue target ctx =>
      take a <- resolveTarget d parent run env target;
      take v <- runOutput d childValue ctx; Done (Some (a,v))
  | OpenOutput _ => Done None
  | _ => Invalid end.

(* One complete-value driver. Combining drivers is a separate operation. *)
Definition storeOutput env (write : option (Address * Value)) := match write with
  | Some (a,v) => store env a v | None => Done env end.
