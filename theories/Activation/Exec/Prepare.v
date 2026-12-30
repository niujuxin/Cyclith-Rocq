Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits
  Cyclith.Activation.Exec.Value
  Cyclith.Activation.Exec.HMap
  Cyclith.Activation.Exec.Conversion
  Cyclith.Activation.Exec.Operands
  Cyclith.Activation.Exec.Region.
Require Import Cyclith.Activation.Spec.Address
  Cyclith.Activation.Spec.Deposit.
Import ListNotations.
Local Open Scope Z_scope.

Fixpoint splitPacked x (ss : list Segment) top : Result (list Piece) := match ss with
  | [] => if Z.eqb top 0 then Done [] else Invalid
  | h :: tail =>
    let n := spanWidth h in let lo := top - Z.pos n in
    take y <- require (sliceBits lo n (szValue x));
    take rest <- splitPacked x tail lo;
    Done (Build_Piece h (Build_SzBits n y) :: rest) end.
Definition arrayPiece a (entry : list nat * SzBits) :=
  take s <- require (traceSegment a (fst entry) 0 (szWidth (snd entry)));
  Done (Build_Piece s (snd entry)).

(* Prepare the complete write before touching storage. Segment separation
   is checked once, across all pieces of this one assignment. *)
Definition prepare a v :=
  if conforms (addressLayout a) v then
    take ws <- (match v with
    | VBits x => take ss <- segments a; splitPacked x ss (Z.pos (szWidth x))
    | VArray _ => collect (arrayPiece a) (leaves (addressLayout a) [] v) end);
    if separateb (map region ws) then Done ws else Unsafe
  else Invalid.

Definition insertBits x lo y :=
  let n := Z.pos (szWidth x) in
  let m := bits.of_Z n (Z.shiftl (Z.ones (Z.pos (szWidth y))) lo) in
  let d := bits.of_Z n (Z.shiftl (Zmod.unsigned (szValue y)) lo) in
  Build_SzBits (szWidth x) (patch (szValue x) m d).
Definition depositOne e w :=
  let s := region w in
  take x <- fetch (readLeaf e (leaf s));
  if Pos.eqb (szWidth (payload w)) (spanWidth s) &&
     (0 <=? startBit s) && (bitLimit s <=? Z.pos (szWidth x)) then
    require (writeLeaf e (leaf s) (insertBits x (startBit s) (payload w)))
  else Invalid.

(* node boundaries without constructing a replacement expression. *)
Definition atType d ty (r : Result Value) :=
  take l <- require (shapeOf d ty); take v <- r; checked l v.
Definition castResult d cv r := atType d (conversion_to cv)
  (take v <- r; take x <- packedValue v;
   take y <- require (runConversion d cv x); Done (VBits y)).

(* The type used by binary is the OUTERMOST converted left operand. *)
Definition inputType x := match x with
  | CapturedOld ty => ty | CapturedConvert cv _ => conversion_to cv end.
Fixpoint runCaptured d old x := match x with
  | CapturedOld _ => old
  | CapturedConvert cv inner => castResult d cv (runCaptured d old inner) end.

Fixpoint runOutput d childValue ctx := match ctx with
  | ChildResult i => atType d i (Done childValue)
  | OutputConvert cv inner => castResult d cv (runOutput d childValue inner) end.
