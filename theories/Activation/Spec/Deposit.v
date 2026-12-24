Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Spec.Storage Cyclith.Activation.Spec.Operators Cyclith.Activation.Spec.Address.
Import ListNotations.
Local Open Scope Z_scope.

(* Each piece is already converted, with data lane zero aligned to the
   least significant lane of its destination. No old data is captured. *)
Record Piece := { region : Segment; payload : SzBits }.
Definition Ready e w := exists x, readLeaf e (leaf (region w)) = Some x /\
  szWidth (payload w) = spanWidth (region w) /\
  0 <= startBit (region w) /\ bitLimit (region w) <= Z.pos (szWidth x).
Definition Effect e ws e' :=
  (forall w a i, In w ws -> Covers (region w) a i ->
    readLane e' a i = Some (lane (szValue (payload w)) (i - startBit (region w)))) /\
  (forall a i, (forall w, In w ws -> ~ Covers (region w) a i) ->
    readLane e' a i = readLane e a i).

(* IEEE §11.4.12. The low part belongs to the suffix. A successful
   partition accounts for the entire RHS, including its high lanes. *)
Fixpoint SplitAt (x : SzBits) (ss : list Segment) (top : Z) (ws : list Piece) : Prop :=
  match ss with
  | [] => top = 0 /\ ws = []
  | h :: tail => exists lo y rest,
      top = lo + Z.pos (spanWidth h) /\ Slice x lo (spanWidth h) (VBits y) /\
      SplitAt x tail lo rest /\ ws = Build_Piece h y :: rest end.

(* §7.6. Each unpacked dimension is visited from its left bound. The
   index here is a position, never the declared integer subscript. *)
Fixpoint leaves (l : Layout) (path : list nat) (v : Value) : list (list nat * SzBits) :=
  match l,v with
  | Packed _,VBits x => [(path,x)]
  | Unpacked _ el,VArray vs => flat_map (fun j =>
      match nth_error vs j with
      | Some y => leaves el (List.app path [j]) y | None => [] end) (seq 0 (List.length vs))
  | _,_ => [] end.
Definition ArrayPiece a (entry : list nat * SzBits) w :=
  Traces a (fst entry) 0 (szWidth (snd entry)) (region w) /\ payload w = snd entry.
Definition Placement a v ws := ValueFits (addressLayout a) v /\
  (match v with
   | VBits x => exists ss, Segments a ss /\ SplitAt x ss (Z.pos (szWidth x)) ws
   | VArray _ => Forall2 (ArrayPiece a) (leaves (addressLayout a) [] v) ws end) /\
  Separate (map region ws).

Definition Stored e a v e' :=
  match a with
  | RootAt l k => ValueFits l v /\ lookup e' k = Some v /\
      forall j, k <> j -> lookup e' j = lookup e j
  | _ => exists ws, Placement a v ws /\ Effect e ws e' end.
