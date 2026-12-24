From Stdlib Require Export ZArith Zmod.Bits.
From Stdlib Require Import Bool.
Local Open Scope Z_scope.

(* A packed leaf carries its actual width. Only an explicit conversion may
   resize it; atWidth checks the width expected by the reader. *)
#[projections(primitive)]
Record SzBits := { szWidth : positive; szValue : bits (Z.pos szWidth) }.

Definition atWidth (w : positive) (v : SzBits) : option (bits (Z.pos w)) :=
  match Pos.eq_dec (szWidth v) w with
  | left e => Some (eq_rect _ (fun k => bits (Z.pos k)) (szValue v) _ e)
  | right _ => None
  end.

Definition szEqb (a b : SzBits) : bool :=
  Pos.eqb (szWidth a) (szWidth b) &&
  Z.eqb (Zmod.unsigned (szValue a)) (Zmod.unsigned (szValue b)).

(* Lane zero is the rightmost packed bit (IEEE 1800-2023 §7.4).
   The total mathematical projection is only used for in-range observations. *)
Definition lane {n} (x : bits n) (i : Z) := Z.testbit (Zmod.unsigned x) i.

(* IEEE §§11.6–11.8. The caller selects the extension from elaborated
   operand types. Either interpretation discards the same high lanes. *)
Definition resizeBits {n} (m : Z) (signExtend : bool) (x : bits n) : bits m :=
  if signExtend then bits.of_Z m (Zmod.signed x) else Zmod.firstn m x.

(* SV {hi, lo} (§11.4.12) puts lo first in Stdlib app. Construct at
   the AST's positive sum to avoid a transport across symbolic widths. *)
Definition catBits {h l} (hi : bits (Z.pos h)) (lo : bits (Z.pos l))
    : bits (Z.pos (h + l)) :=
  bits.of_Z (Z.pos (h + l)) (Z.lor (Zmod.unsigned lo)
    (Z.shiftl (Zmod.unsigned hi) (Z.pos l))).

(* §11.5.1: use an already-resolved LSB offset, not an SV index. The Cyclith
   safety profile rejects even partial overhangs before shifting. *)
Definition sliceBits {n} (start : Z) (w : positive) (x : bits n)
    : option (bits (Z.pos w)) :=
  if (0 <=? start) && (start + Z.pos w <=? n) then
    Some (bits.of_Z (Z.pos w) (Z.shiftr (Zmod.unsigned x) start))
  else None.

(* A set bit in the coverage selects new data. Uncovered bits survive. *)
Definition patch {w} (old mask data : bits w) :=
  Zmod.or (Zmod.and old (Zmod.not mask)) (Zmod.and data mask).
