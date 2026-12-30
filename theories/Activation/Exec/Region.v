Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits
  Cyclith.Activation.Exec.Value
  Cyclith.Activation.Exec.HMap
  Cyclith.Activation.Exec.Operands
  Cyclith.Activation.Exec.Operators.
Require Import Cyclith.Activation.Spec.Storage
  Cyclith.Activation.Spec.Operators
  Cyclith.Activation.Spec.Address.
Import ListNotations.

Definition locate d t l w := match l with
  | Packed _ =>
    take dim <- require (dimension d (List.length (type_table d)) t);
    let '(r,stride) := dim in
    take ij <- bounds r w;
    let '(i,j) := ij in
    Done (Lanes (Z.of_N (extent r - 1 - j) * Z.pos stride)%Z (N.succ_pos (j-i) * stride)%positive)
  | Unpacked r _ =>
    take ij <- bounds r w;
    let '(i,j) := ij in
    Done (match w with Single _ => ElementAt (N.to_nat i)
        | _ => ArrayPart (N.to_nat i) (S (N.to_nat (j-i))) end) end.
Definition locateField d fi :=
  take f <- require (table_lookup field_id_eq_dec fi (field_table d));
  take p <- require (packedAtb d (field_type f));
  Done (Lanes (Z.of_N (packed_lsb_offset f)) (packed_width p)).
Definition destination d owner i :=
  take s <- require (table_lookup symbol_id_eq_dec i (symbol_table d));
  match static_value s with
  | Some _ => Invalid
  | None => if writableb (value_role s) then require (slotOf owner i s) else Invalid end.

Definition project v u := match v,u with
  | VBits x,Lanes start width => extract x start width
  | VArray xs,ElementAt i => require (nth_error xs i)
  | VArray xs,ArrayPart i n => Done (VArray (firstn n (skipn i xs)))
  | _,_ => Invalid end.

Fixpoint traceSegment (a : Address) path (lo : Z) (n : positive) : option Segment := match a with
  | RootAt _ k => Some (Build_Segment (Build_LeafAddr k path) lo n)
  | Within _ b (Lanes i _) => traceSegment b path (i + lo)%Z n
  | Within _ b (ElementAt i) => traceSegment b (i :: path) lo n
  | Within _ b (ArrayPart i count) => match path with
      | j :: rest => if Nat.ltb j count then traceSegment b ((i+j)%nat :: rest) lo n else None
      | [] => None end
  | Joined _ _ => None end.
Definition singleSegment a := match addressLayout a with
  | Packed p => take s <- require (traceSegment a [] 0%Z (packed_width p)); Done [s]
  | _ => Invalid end.
Fixpoint segments (a : Address) : Result (list Segment) := match a with
  | Joined _ aa => segmentsAll aa
  | _ => singleSegment a end
with segmentsAll (aa : Addresses) : Result (list Segment) := match aa with
  | NoMore => Done []
  | More a tail => take hs <- segments a; take ts <- segmentsAll tail; Done (List.app hs ts) end.

Definition sameSlot a b := match a,b with
  | InstanceSlot i,InstanceSlot j | LocalSlot i,LocalSlot j =>
      if symbol_id_eq_dec i j then true else false
  | _,_ => false end.
Definition sameLeaf a b := sameSlot (slot a) (slot b) &&
  if list_eq_dec Nat.eq_dec (positions a) (positions b) then true else false.
Definition apartb s t := negb (sameLeaf (leaf s) (leaf t)) ||
  Z.leb (bitLimit s) (startBit t) || Z.leb (bitLimit t) (startBit s).
Fixpoint separateb (ss : list Segment) := match ss with
  | [] => true | h :: t => forallb (apartb h) t && separateb t end.
Definition packedPlan a := take ss <- segments a; if separateb ss then Done ss else Unsafe.
