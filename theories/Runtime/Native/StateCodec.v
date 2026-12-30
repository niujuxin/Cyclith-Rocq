From Stdlib Require Import FMapPositive List.
From Cyclith.IR Require Export IR.
From Cyclith.Activation.Exec Require Export SzBits Value HMap.
From Cyclith.Runtime Require Export Native.ValueCodec Cycle.MTrsBase.
Import ListNotations.

(* The generator supplies concrete keys. Only trie lookup has to reduce;
   neither an array nor a nested record has to be destructed. *)
Definition mkNode (fields : list (SymbolId * Value)) (children : list (InstanceId * HMap)) :=
  fold_right (fun p m => install m (fst p) (snd p))
    (Node (fold_right (fun p m => PositiveMap.add (symbolKey (fst p)) (snd p) m)
            (PositiveMap.empty Value) fields) (PositiveMap.empty HMap)) children.

Definition readField {A} (c : ValueCodec A) m s :=
  match lookup (enter m) (InstanceSlot s) with
  | Some v => unpackValue c v | None => None end.

Definition readChild (A : Type) `{StructuredState A} m j :=
  match child m j with Some t => decodeState t | None => None end.

Lemma readField_pack {A} (c : ValueCodec A) m s x :
  lookup (enter m) (InstanceSlot s) = Some (packValue c x) ->
  readField c m s = Some x.
Proof. intro E. unfold readField. rewrite E. apply unpack_pack. Qed.

Lemma readChild_encode {A} `{StructuredState A} m j (x : A) :
  child m j = Some (encodeState x) -> readChild A m j = Some x.
Proof. intro E. unfold readChild. rewrite E. apply decode_encode. Qed.
