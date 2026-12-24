Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Core.Layout.
Require Import Cyclith.Activation.Exec.SzBits.
Import ListNotations.

(* IEEE 1800-2023 §7.4. Slang's FixedSizeUnpackedArrayType contributes
   one dimension. Packed arrays and structures share a single packed leaf. *)
Inductive Value := VBits : SzBits -> Value | VArray : list Value -> Value.

(* Check the signed distance before converting to a position. Otherwise a
   negative distance could alias position zero. indexAt is the WF convention
   for declaration-order aggregate slots, including descending ranges. *)
Definition position (r : DeclRange) (i : Z) : option N :=
  let delta := if Z.leb (range_left r) (range_right r)
               then (i - range_left r)%Z else (range_left r - i)%Z in
  if Z.leb 0 delta && N.ltb (Z.to_N delta) (extent r)
  then Some (Z.to_N delta) else None.

(* Packed indexing counts elements from the right, in units of the
   element's packed width. sliceBits consumes the resulting bit offset. *)
Definition packedOffset (r : DeclRange) (stride : positive) (i : Z) :=
  option_map (fun n => (Z.of_N (extent r - 1 - n) * Z.pos stride)%Z) (position r i).

(* Paths contain resolved positions, never source indices. Empty paths
   denote the entire object. No unpacked dimension is flattened. *)
Fixpoint valueAt (path : list nat) (v : Value) : option Value :=
  match path, v with
  | [], _ => Some v
  | i :: tail, VArray xs =>
      match nth_error xs i with Some x => valueAt tail x | None => None end
  | _, _ => None
  end.

Fixpoint layoutAt (path : list nat) (l : Layout) : option Layout :=
  match path, l with
  | [], _ => Some l
  | i :: tail, Unpacked r el =>
      if N.ltb (N.of_nat i) (extent r) then layoutAt tail el else None
  | _, _ => None
  end.

(* Rebuild the prefix only. replaceLeaf validates the position with
   nth_error before using this helper; no update can grow the list. *)
Fixpoint setNth {A} (i : nat) (y : A) (xs : list A) :=
  match xs, i with
  | [], _ => []
  | _ :: rest, O => y :: rest
  | x :: rest, S j => x :: setNth j y rest
  end.

Definition leafAt path v :=
  match valueAt path v with Some (VBits x) => Some x | _ => None end.

(* This is replacement of an existing leaf, not allocation. Explicit SV
   conversions and packed masking take place before replacement. *)
Fixpoint replaceLeaf (path : list nat) (y : SzBits) (v : Value) : option Value :=
  match path, v with
  | [], VBits x => if Pos.eq_dec (szWidth x) (szWidth y) then Some (VBits y) else None
  | i :: tail, VArray xs =>
      match nth_error xs i with
      | Some x => option_map (fun z => VArray (setNth i z xs)) (replaceLeaf tail y x)
      | None => None end
  | _, _ => None
  end.
