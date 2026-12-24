Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Spec.Bits Cyclith.Activation.Spec.Storage Cyclith.Activation.Spec.Operands.
Import ListNotations.

Inductive Result (A : Type) := Done : A -> Result A | Missing | Invalid | Unsafe | Exhausted.
Arguments Done {A} _.
Arguments Missing {A}.
Arguments Invalid {A}.
Arguments Unsafe {A}.
Arguments Exhausted {A}.
Definition next {A B} (x : Result A) (k : A -> Result B) := match x with
  | Done a => k a | Missing => Missing | Invalid => Invalid
  | Unsafe => Unsafe | Exhausted => Exhausted end.
Notation "'take' x '<-' a ';' b" := (next a (fun x => b))
  (at level 10, x name, a at level 100, b at level 200).
Definition require {A} (x : option A) : Result A :=
  match x with Some a => Done a | None => Invalid end.
Definition fetch {A} (x : option A) : Result A :=
  match x with Some a => Done a | None => Missing end.
Definition safe {A} (x : option A) : Result A :=
  match x with Some a => Done a | None => Unsafe end.
Definition packedValue v := match v with VBits x => Done x | VArray _ => Invalid end.

Fixpoint conforms (l : Layout) (v : Value) : bool := match l,v with
  | Packed p,VBits x => Pos.eqb (szWidth x) (packed_width p)
  | Unpacked r el,VArray xs => N.eqb (N.of_nat (List.length xs)) (extent r) &&
      forallb (conforms el) xs
  | _,_ => false end.
Definition checked l v := if conforms l v then Done v else Invalid.

Fixpoint collect {A B} (f : A -> Result B) xs := match xs with
  | [] => Done []
  | x :: tail => take y <- f x; take ys <- collect f tail; Done (y :: ys) end.
Definition decodeBit b := match b with
  | Bit0 => Done false | Bit1 => Done true | BitX | BitZ => Unsafe end.
Fixpoint materialize (l : Layout) (c : StaticValue) : Result Value :=
  match l,c with
  | Packed p,StaticBits bs =>
      if N.eqb (N.of_nat (List.length bs)) (width p) then
        take digits <- collect decodeBit bs;
        Done (VBits (Build_SzBits (packed_width p)
          (bits.of_Z (Z.pos (packed_width p)) (unsignedDigits digits))))
      else Invalid
  | Unpacked r el,StaticElements xs =>
      if N.eqb (N.of_nat (List.length xs)) (extent r) then
        take vs <- collect (materialize el) xs; Done (VArray vs)
      else Invalid
  | _,_ => Invalid end.

Definition runRead d owner env i l :=
  take s <- require (table_lookup symbol_id_eq_dec i (symbol_table d));
  match static_value s with
  | Some c => materialize l (constant_payload c)
  | None => take a <- require (slotOf owner i s);
            take v <- fetch (lookup env a); checked l v end.

Definition finishCall f out := match out with
  | Returned x => Done x
  | FellThrough env => fetch (lookup env (LocalSlot (result_symbol f))) end.
