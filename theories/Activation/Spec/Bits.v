From Stdlib Require Import List.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Activation.Exec.SzBits.
Require Import Cyclith.Activation.Spec.Rules.
Import ListNotations.
Local Open Scope Z_scope.

(* Reference model: digits are ordered from least to most significant.
   These definitions are independent of Zmod operations and testbit. *)
Fixpoint unsignedDigits (bs : list bool) : Z :=
  match bs with
  | [] => 0
  | b :: tail => 2 * unsignedDigits tail + Z.b2z b
  end.

Definition signedDigits (bs : list bool) : Z :=
  unsignedDigits bs - (if last bs false then 2 ^ Z.of_nat (length bs) else 0).

Definition toLSB {n} (x : bits n) : list bool :=
  map (fun i => lane x (Z.of_nat i)) (seq 0 (Z.to_nat n)).

Definition isSigned p := match packed_sign p with Signed => true | Unsigned => false end.

(* IEEE §§6.19.4, 6.24.1, 11.8.2–3. These are typed, packed integral
   steps. A signing cast changes interpretation without changing lanes. *)
Definition Converted k p q (x y : SzBits) : Prop :=
  k <> CBitstream /\ szWidth x = packed_width p /\ szWidth y = packed_width q /\
  forall i, (0 <= i < Z.pos (packed_width q))%Z ->
    lane (szValue y) i = Resize (Z.pos (packed_width p)) i
      (ExtendSign (match k with CPropagated => true | _ => false end)
        (isSigned p) (isSigned q)) (lane (szValue x)).
