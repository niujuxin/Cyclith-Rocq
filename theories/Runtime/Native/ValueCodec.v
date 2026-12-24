From Stdlib Require Import Vector Eqdep_dec.
Require Import Cyclith.Activation.Exec.Value.
Require Import Cyclith.Activation.Exec.SzBits.

#[projections(primitive)]
Record ValueCodec (A : Type) := {
  packValue : A -> Value;
  unpackValue : Value -> option A;
  zeroValue : A;
  unpack_pack : forall x, unpackValue (packValue x) = Some x
}.

Arguments packValue {A} _ _.
Arguments unpackValue {A} _ _.
Arguments zeroValue {A} _.
Arguments unpack_pack {A} _ _.

Definition bitsCodec (w : positive) : ValueCodec (bits (Z.pos w)).
Proof.
  refine {| packValue := fun x => VBits (Build_SzBits w x);
            unpackValue := fun v =>
              match v with VBits sb => atWidth w sb | VArray _ => None end;
            zeroValue := bits.of_Z (Z.pos w) 0 |}.
  intros x. cbn. unfold atWidth. cbn [szWidth szValue].
  destruct (Pos.eq_dec w w) as [e|ne]; [|contradiction].
  rewrite (UIP_dec Pos.eq_dec e eq_refl). reflexivity.
Defined.

Fixpoint packVector {A} (c : ValueCodec A) {n} (xs : Vector.t A n) : list Value :=
  match n as k return Vector.t A k -> list Value with
  | O => fun _ => @List.nil Value
  | S k => fun ys => @List.cons Value (packValue c (Vector.hd ys)) (packVector c (Vector.tl ys))
  end xs.

Fixpoint unpackVector {A} (c : ValueCodec A) (n : nat) (vs : list Value)
    : option (Vector.t A n) :=
  match n as k return list Value -> option (Vector.t A k) with
  | O => fun values =>
      match values with
      | @List.nil _ => Some (@Vector.nil A)
      | _ => None
      end
  | S k => fun values =>
      match values with
      | @List.nil _ => None
      | @List.cons _ v rest =>
          match unpackValue c v, unpackVector c k rest with
          | Some x, Some xs => Some (@Vector.cons A x k xs)
          | _, _ => None
          end
      end
  end vs.

Lemma unpackVector_packVector {A} (c : ValueCodec A) n (xs : Vector.t A n) :
  unpackVector c n (packVector c xs) = Some xs.
Proof.
  induction xs as [|x n xs IH].
  - reflexivity.
  - change
      (match unpackValue c (packValue c x),
             unpackVector c n (packVector c xs) with
       | Some y, Some ys => Some (Vector.cons A y n ys)
       | _, _ => None
       end = Some (Vector.cons A x n xs)).
    rewrite (unpack_pack c x), IH. reflexivity.
Qed.

Definition arrayCodec (n : nat) {A} (c : ValueCodec A) : ValueCodec (Vector.t A n).
Proof.
  refine {| packValue := fun xs => VArray (packVector c xs);
            unpackValue := fun v =>
              match v with
              | VArray vs => unpackVector c n vs
              | VBits _ => None
              end;
            zeroValue := Vector.const (zeroValue c) n |}.
  intro xs. cbn. apply unpackVector_packVector.
Defined.
