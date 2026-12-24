Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value.
Require Import Cyclith.Activation.Spec.Bits.
Import ListNotations.
Local Open Scope Z_scope.

Definition raw x := Zmod.unsigned (szValue x).
Definition integer p x := if isSigned p then Zmod.signed (szValue x) else raw x.
Definition nonzero x := negb (raw x =? 0).
Definition number w z := Build_SzBits w (bits.of_Z (Z.pos w) z).
Definition flag b := number 1 (Z.b2z b).
Definition atInput x z := number (szWidth x) z.

(* IEEE §§11.4.3, 11.4.7–9. Complement only the final reduction. *)
Definition unary op x :=
  let digits := toLSB (szValue x) in
  match op with
  | UPlus => x | UNeg => atInput x (- raw x) | UBitNot => atInput x (Z.lnot (raw x))
  | ULogicalNot => flag (negb (nonzero x))
  | URedAnd => flag (fold_right andb true digits)
  | URedNand => flag (negb (fold_right andb true digits))
  | URedOr => flag (fold_right orb false digits)
  | URedNor => flag (negb (fold_right orb false digits))
  | URedXor => flag (fold_right xorb false digits)
  | URedXnor => flag (negb (fold_right xorb false digits)) end.

(* §§20.5, 20.9. Signing changes the type, never the stored lanes. *)
Definition builtin op x := match op with
  | SigningSigned | SigningUnsigned => x
  | _ => let n := count_occ Bool.bool_dec (toLSB (szValue x)) true in
    match op with
    | CountOnes => number 32 (Z.of_nat n)
    | OneHot => flag (Nat.eqb n 1)
    | _ => flag (Nat.leb n 1) end end.

(* §11.4.10. A count is unsigned at its own width. Saturation is essential
   for large counts: never construct an integer of size 2^count. *)
Definition shift (goLeft arithmetic : bool) x y :=
  let n := Z.min (raw y) (Z.pos (szWidth x)) in
  atInput x (if goLeft then Z.shiftl (raw x) n else
    Z.shiftr (if arithmetic then Zmod.signed (szValue x) else raw x) n).

(* §§11.4, 11.6–8. BinaryOK gives a common numeric type except for
   logical operators and shift counts. p is the converted LEFT type. *)
Definition binary op p x y : option SzBits :=
  let a := integer p x in let b := integer p y in
  let low z := Some (atInput x z) in let test t := Some (flag t) in
  match op with
  | BAdd => low (a + b) | BSub => low (a - b) | BMul => low (a * b)
  | BDiv => if b =? 0 then None else low (Z.quot a b)
  | BMod => if b =? 0 then None else low (Z.rem a b)
  | BAnd => low (Z.land (raw x) (raw y)) | BOr => low (Z.lor (raw x) (raw y))
  | BXor => low (Z.lxor (raw x) (raw y)) | BXnor => low (Z.lnot (Z.lxor (raw x) (raw y)))
  | BEq => test (a =? b) | BNe => test (negb (a =? b))
  | BLt => test (a <? b) | BLe => test (a <=? b)
  | BGt => test (b <? a) | BGe => test (b <=? a)
  | BLogicalAnd => test (nonzero x && nonzero y)
  | BLogicalOr => test (nonzero x || nonzero y)
  | BShl | BAshl => Some (shift true false x y)
  | BShr => Some (shift false false x y)
  | BAshr => Some (shift false (isSigned p) x y) end.

Definition short op x := match op with
  | BLogicalAnd => if nonzero x then None else Some false
  | BLogicalOr => if nonzero x then Some true else None
  | _ => None end.

(* §11.4.12. An empty sequence has no packed value. *)
Definition joinBits hi lo := Build_SzBits (szWidth hi + szWidth lo)
  (catBits (szValue hi) (szValue lo)).
Fixpoint concatenate (xs : list Value) : option SzBits := match xs with
  | [VBits x] => Some x
  | VBits x :: rest => option_map (joinBits x) (concatenate rest)
  | _ => None end.
Definition aggregate l vs := match l with
  | Packed _ => option_map VBits (concatenate vs)
  | Unpacked _ _ => Some (VArray vs) end.

(* §§7.4, 11.5. A fixed part preserves written direction. An indexed part
   names a numeric interval; reorder its endpoints in declaration order. *)
Inductive Window := Single : Z -> Window | Fixed : DeclRange -> Window
  | Interval : Z -> Z -> Window.
Definition upward base n := Interval base (base + Z.pos n - 1).
Definition downward base n := Interval (base - Z.pos n + 1) base.
Definition endpoints r w := match w with
  | Single i => (i,i) | Fixed f => (range_left f,range_right f)
  | Interval a b => if range_left r <=? range_right r then (a,b) else (b,a) end.
Definition Bounds r w first final :=
  let '(a,b) := endpoints r w in
  (first <= final < extent r)%N /\ a = indexAt r first /\ b = indexAt r final.

(* Enum bases may themselves be packed arrays. Strip aliases and enums
   before taking a range; an integer atom or struct has implicit [w-1:0]. *)
Fixpoint dimension d fuel i : option (DeclRange * positive) := match fuel with
  | O => None
  | S n => match resolve d i with
    | Some (_,TyPackedArray r j _) => option_map (fun p => (r,packed_width p)) (packedAtb d j)
    | Some (_,TyEnum _ j _ _) => dimension d n j
    | Some (_,TyPackedStruct _ _ p) => Some (Build_DeclRange (Z.pos (packed_width p)-1) 0,1%positive)
    | Some (_,TyIntegral a) => Some (Build_DeclRange (Z.pos (packed_width (atomic_packed a))-1) 0,1%positive)
    | _ => None end end.

Definition Slice x start w v := exists (y : bits (Z.pos w)),
  v = VBits (Build_SzBits w y) /\ 0 <= start /\ start + Z.pos w <= Z.pos (szWidth x) /\
  forall i, 0 <= i < Z.pos w -> lane y i = lane (szValue x) (start+i).
Definition Member d fi x v := exists f p,
  table_lookup field_id_eq_dec fi (field_table d) = Some f /\
  packedAtb d (field_type f) = Some p /\
  Slice x (Z.of_N (packed_lsb_offset f)) (packed_width p) v.
Definition SelectedValue d t base w v := match base with
  | VBits x => exists r s i j,
      dimension d (List.length (type_table d)) t = Some (r,s) /\ Bounds r w i j /\
      Slice x (Z.of_N (extent r - 1 - j) * Z.pos s) (N.succ_pos (j-i) * s)%positive v
  | VArray xs => exists r el i j,
      shapeOf d t = Some (Unpacked r el) /\ Bounds r w i j /\
      match w with
      | Single _ => nth_error xs (N.to_nat i) = Some v
      | _ => v = VArray (firstn (S (N.to_nat (j-i))) (skipn (N.to_nat i) xs)) end end.
