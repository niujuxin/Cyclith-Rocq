Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Spec.Bits Cyclith.Activation.Spec.Storage.
Import ListNotations.

(* IEEE §§5.7, 6.20, 7.4. These rules are for demanded ordinary values,
   not wildcard masks. A known payload may still have the wrong shape. *)
Definition tag (b : bool) := if b then Bit1 else Bit0.
Fixpoint Known (l : Layout) (c : StaticValue) : Prop :=
  match l,c with
  | Packed _, StaticBits bs => Forall (fun b => b = Bit0 \/ b = Bit1) bs
  | Unpacked _ el, StaticElements xs => Forall (Known el) xs
  | _,_ => False end.

Fixpoint Represents (l : Layout) (c : StaticValue) (v : Value) : Prop :=
  match l,c,v with
  | Packed p, StaticBits bs, VBits x =>
      szWidth x = packed_width p /\ bs = map tag (toLSB (szValue x))
  | Unpacked r el, StaticElements xs, VArray vs =>
      N.of_nat (List.length xs) = extent r /\ Forall2 (Represents el) xs vs
  | _,_,_ => False end.

(* The symbol table determines whether a read needs storage. WF.Storage
   restricts static_value to immutable rows; UsesOK supplies visibility. *)
Definition Reads d owner env i l v := exists s,
  table_lookup symbol_id_eq_dec i (symbol_table d) = Some s /\
  match static_value s with
  | Some c => Represents l (constant_payload c) v
  | None => exists a, slotOf owner i s = Some a /\ lookup env a = Some v /\ ValueFits l v
  end.

(* The caller supplies fully evaluated, converted arguments. The right fold
   is immaterial under WFFunction's NoDup premise. No caller storage is copied. *)
Definition frame (fs : list Formal) (vs : list Value) :=
  fold_right (fun pair e => bind e (LocalSlot (formal_symbol (fst pair))) (snd pair))
    emptyEnv (combine fs vs).

Inductive Exit := Returned : Value -> Exit | FellThrough : Env -> Exit.
Definition Yields (f : Function) (out : Exit) v := match out with
  | Returned x => x = v
  | FellThrough env => lookup env (LocalSlot (result_symbol f)) = Some v end.
