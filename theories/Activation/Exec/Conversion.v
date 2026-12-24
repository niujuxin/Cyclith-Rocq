Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Core.Packed.
Require Import Cyclith.Activation.Exec.SzBits.

Definition convertPacked k p q (x : SzBits) : option SzBits :=
  let resize (info : PackedInfo) := Some (Build_SzBits (packed_width q)
    (resizeBits (Z.pos (packed_width q))
      (match packed_sign info with Signed => true | Unsigned => false end) (szValue x))) in
  if Pos.eqb (szWidth x) (packed_width p) then
    match k with
    | CPropagated => resize q
    | CImplicit | CExplicit => resize p
    | CBitstream => None end
  else None.

(* At the AST boundary inspect the operand and result types separately.
   WFExpr ties these to conversion_from and conversion_to. *)
Definition runConversion (d : TypedDesign) (cv : Conversion) (x : SzBits) :=
  match packedAtb d (conversion_from cv), packedAtb d (conversion_to cv) with
  | Some p, Some q => convertPacked (conversion_kind cv) p q x
  | _,_ => None end.
