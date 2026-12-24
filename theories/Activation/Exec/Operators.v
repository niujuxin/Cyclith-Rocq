Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.Conversion Cyclith.Activation.Exec.Operands.
Require Import Cyclith.Activation.Spec.Operators.
Import ListNotations.

Definition bounds r w :=
  let '(a,b) := endpoints r w in
  take i <- safe (position r a);
  take j <- safe (position r b);
  if N.leb i j then Done (i,j) else Unsafe.

Definition extract x start width :=
  take y <- safe (sliceBits start width (szValue x)); Done (VBits (Build_SzBits width y)).

Definition selectValue d t v w := match v with
  | VBits x =>
    take dim <- require (dimension d (List.length (type_table d)) t);
    let '(r,stride) := dim in
    take ij <- bounds r w;
    let '(i,j) := ij in
    extract x (Z.of_N (extent r - 1 - j) * Z.pos stride)%Z
      (N.succ_pos (j-i) * stride)%positive
  | VArray xs =>
    match shapeOf d t with
    | Some (Unpacked r _) =>
      take ij <- bounds r w;
      let '(i,j) := ij in
      match w with
      | Single _ => require (nth_error xs (N.to_nat i))
      | _ => Done (VArray (firstn (S (N.to_nat (j-i))) (skipn (N.to_nat i) xs))) end
    | _ => Invalid end end.

Definition memberValue d fi x :=
  take f <- require (table_lookup field_id_eq_dec fi (field_table d));
  take p <- require (packedAtb d (field_type f));
  extract x (Z.of_N (packed_lsb_offset f)) (packed_width p).

Definition asIndex d t v :=
  take x <- packedValue v;
  take p <- require (packedAtb d t); Done (integer p x).
