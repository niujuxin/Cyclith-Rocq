Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap Cyclith.Activation.Exec.Operands Cyclith.Activation.Exec.Address.
Require Import Cyclith.Activation.Spec.Address Cyclith.Activation.Spec.Deposit.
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
Fixpoint deposit e (ws : list Piece) := match ws with
  | [] => Done e
  | h :: tail => take mid <- depositOne e h; deposit mid tail end.

(* A whole symbol can be defined before its first read. Partial writes
   preserve the rest of a present object; they cannot invent old lanes. *)
Definition store e a v := match a with
  | RootAt l k => take x <- checked l v; Done (bind e k x)
  | _ => take ws <- prepare a v; deposit e ws end.
