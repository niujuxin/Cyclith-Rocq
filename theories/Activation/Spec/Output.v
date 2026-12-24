Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Spec.Storage Cyclith.Activation.Spec.Eval Cyclith.Activation.Spec.Address Cyclith.Activation.Spec.Deposit.

(* IEEE 1800-2023 §§23.3.3.2, 23.3.3.5, 23.3.3.8. A child supplies a
   value, not an expression in the parent's scope. The hole preserves
   even an unpacked value; each surrounding cast is packed. *)
Fixpoint OutputEval d (childValue : Value) ctx v : Prop := match ctx with
  | ChildResult i => exists l, shapeOf d i = Some l /\ ValueFits l childValue /\ v = childValue
  | OutputConvert cv inner => exists x, OutputEval d childValue inner (VBits x) /\ Cast d cv x v end.

(* An open association has no parent destination. It does not disable
   the child instance. Only the target can read the parent environment. *)
Definition OutputTransfer d parent body env binding childValue write := match binding with
  | OutputValue target ctx => exists a v, Resolves d parent body env target a /\
      OutputEval d childValue ctx v /\ write = Some (a,v)
  | OpenOutput _ => write = None
  | _ => False end.
Definition OutputEffect env (write : option (Address * Value)) after := match write with
  | None => after = env | Some (a,v) => Stored env a v after end.
