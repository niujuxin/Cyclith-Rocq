From Stdlib Require Import Arith.PeanoNat.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Core.Layout Cyclith.Check.Core.Expr.
Import ListNotations.

(* IEEE 1800-2023 §12.5.1. statements.cpp materializes a static casez
   pattern LSB first. Cyclith admits Z/? wildcards but rejects X patterns.
   The value bit under a wildcard is canonically zero in the export. *)
Inductive MaskBits : list StaticBit -> list bool -> list bool -> Prop :=
| MaskEnd : MaskBits [] [] []
| MaskZero bs cs vs : MaskBits bs cs vs -> MaskBits (Bit0::bs) (true::cs) (false::vs)
| MaskOne bs cs vs : MaskBits bs cs vs -> MaskBits (Bit1::bs) (true::cs) (true::vs)
| MaskWild bs cs vs : MaskBits bs cs vs -> MaskBits (BitZ::bs) (false::cs) (false::vs).
Fixpoint maskBitsb (bs : list StaticBit) (cs vs : list bool) :=
  match bs,cs,vs with
  | [],[],[] => true
  | Bit0::b,true::c,false::v | Bit1::b,true::c,true::v
  | BitZ::b,false::c,false::v => maskBitsb b c v
  | _,_,_ => false end.
Lemma maskBitsb_sound bs cs vs : maskBitsb bs cs vs = true -> MaskBits bs cs vs.
Proof.
  revert cs vs. induction bs as [|b bs IH].
  - intros [|c cs] [|v vs]; try discriminate. intro; constructor.
  - destruct b; intros [|[] cs] [|[] vs]; cbn [maskBitsb]; intro H;
      try discriminate; constructor; now apply IH.
Qed.

Section Cases.
Context (d : TypedDesign) (mode : CaseMode) (p : PackedInfo).
Definition WFLabel (l : CaseLabel) : Prop := match mode,l with
  | ExactCase,ValueLabel x => exists q, PackedExpr d x q /\ numeric q = numeric p
  | StaticCaseZ,MaskLabel m => N.pos (mask_width m) = width p /\
      N.of_nat (List.length (original_case_bits m)) = width p /\
      MaskBits (original_case_bits m) (care_bits m) (value_bits m)
  | _,_ => False end.
Definition labelb (l : CaseLabel) := match mode,l with
  | ExactCase,ValueLabel x => match inferPacked d x with
      | Some q => sameNum (numeric q) (numeric p) | None => false end
  | StaticCaseZ,MaskLabel m => N.eqb (N.pos (mask_width m)) (width p) &&
      N.eqb (N.of_nat (List.length (original_case_bits m))) (width p) &&
      maskBitsb (original_case_bits m) (care_bits m) (value_bits m)
  | _,_ => false end.
Lemma labelb_sound l : labelb l = true -> WFLabel l.
Proof.
  unfold labelb, WFLabel. destruct mode,l as [x|m]; try discriminate.
  - destruct (inferPacked d x) as [q|] eqn:E; [|discriminate]. intro H.
    exists q. split; [now apply inferPacked_sound|now apply sameNum_spec].
  - rewrite !andb_true_iff, !N.eqb_eq. intros [[W L] M].
    split; [assumption|]. split; [assumption|now apply maskBitsb_sound].
Qed.

(* §12.5: default is a fallback regardless of its written position.
   Keep checking labels after it. Statement recursion checks arm bodies. *)
Fixpoint defaultCount (xs : CaseArmSeq) : nat := match xs with
  | CANil => O | CACons _ _ _ tail => defaultCount tail
  | CADefault _ _ tail => S (defaultCount tail) end.
Fixpoint WFLabels (xs : CaseArmSeq) : Prop := match xs with
  | CANil => True
  | CACons _ ls _ tail => Forall WFLabel (@ne_head _ ls :: @ne_tail _ ls) /\ WFLabels tail
  | CADefault _ _ tail => WFLabels tail end.
Fixpoint labelsb (xs : CaseArmSeq) := match xs with
  | CANil => true
  | CACons _ ls _ tail => forallb labelb (@ne_head _ ls :: @ne_tail _ ls) && labelsb tail
  | CADefault _ _ tail => labelsb tail end.
Lemma labelsb_sound xs : labelsb xs = true -> WFLabels xs.
Proof.
  induction xs as [|a ls body tail IH|a body tail IH]; cbn [labelsb WFLabels]; auto.
  rewrite andb_true_iff. intros [L R]. split; [|now apply IH].
  apply Forall_forall. rewrite forallb_forall in L. intros x H. now apply labelb_sound, L.
Qed.
End Cases.

Definition WFCaseHead d mode x xs := xs <> CANil /\ (defaultCount xs <= 1)%nat /\
  exists p, PackedExpr d x p /\ WFLabels d mode p xs.
Definition checkCaseHead d mode x xs :=
  (match xs with CANil => false | _ => true end) && Nat.leb (defaultCount xs) 1 &&
  match inferPacked d x with Some p => labelsb d mode p xs | None => false end.
Theorem checkCaseHead_sound d mode x xs :
  checkCaseHead d mode x xs = true -> WFCaseHead d mode x xs.
Proof.
  unfold checkCaseHead, WFCaseHead. rewrite !andb_true_iff. intros [[A B] C].
  split; [destruct xs; congruence|]. split; [now apply Nat.leb_le|].
  destruct (inferPacked d x) as [p|] eqn:E; [|discriminate]. exists p.
  split; [now apply inferPacked_sound|now apply labelsb_sound].
Qed.
