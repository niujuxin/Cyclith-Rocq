(* Local SystemVerilog rules over already interpreted inputs. The caller
   must establish the widths, conversion contexts and execution order. *)
From Stdlib Require Import ZArith.
Local Open Scope Z_scope.

(* IEEE 1800-2023 §11.4.3. Cyclith excludes a demanded zero divisor.
   Use truncation toward zero before reducing to the operation width. *)
Definition DivRem (a b q r : Z) : Prop :=
  b <> 0 /\ q = Z.quot a b /\ r = Z.rem a b.

(* §§11.8.2-3. Slang ConversionExpression: use the propagated type for
   operand propagation, the RHS type for assignment. These are the only
   two contexts covered here; explicit casts need separate treatment. *)
Definition ExtendSign (propagated sourceSigned targetSigned : bool) :=
  if propagated then targetSigned else sourceSigned.

(* §§11.6-11.8. For a positive source width and a valid destination
   offset i, count from the LSB, independent of declaration direction. *)
Definition Resize (width i : Z) (extendSign : bool) (source : Z -> bool) :=
  if i <? width then source i
  else if extendSign then source (width - 1) else false.

(* §§11.3.5, 11.4.7. Each predicate describes successful truth values. *)
Definition LogicalAnd (left right : bool -> Prop) (result : bool) : Prop :=
  (left false /\ result = false) \/ (left true /\ right result).

(* §§4.6, 10.4.2. Two ordered nonblocking writes to one lane, already captured. *)
Definition LastWrite (old covers1 data1 covers2 data2 : bool) :=
  if covers2 then data2 else if covers1 then data1 else old.
