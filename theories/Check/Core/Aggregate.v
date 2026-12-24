Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Core.Tables Cyclith.Check.Core.Layout Cyclith.Check.Core.Hierarchy Cyclith.Check.Core.Packed.
Import ListNotations.
Local Open Scope N_scope.

(* IEEE 1800-2023 §§7.4, 10.9. StaticElements follows declaration order;
   a rectangular array cannot be validated by its bitstream length alone. *)
Fixpoint Fits (l : Layout) (v : StaticValue) : Prop :=
  match l, v with
  | Packed p, StaticBits bs => N.of_nat (List.length bs) = width p
  | Unpacked r el, StaticElements vs =>
      N.of_nat (List.length vs) = extent r /\ Forall (Fits el) vs
  | _, _ => False end.
Fixpoint fitsb (l : Layout) (v : StaticValue) : bool :=
  match l, v with
  | Packed p, StaticBits bs => N.of_nat (List.length bs) =? width p
  | Unpacked r el, StaticElements vs =>
      (N.of_nat (List.length vs) =? extent r) && forallb (fitsb el) vs
  | _, _ => false end.
Lemma fitsb_sound l v : fitsb l v = true -> Fits l v.
Proof.
  revert v. induction l as [p|r el IH]; intros [bs|vs]; simpl; try discriminate.
  - apply N.eqb_eq.
  - rewrite andb_true_iff, N.eqb_eq, forallb_forall, Forall_forall.
    intros [W H]. split; [exact W|]. intros x M. now apply IH, H.
Qed.

(* Slang expands keys/defaults before emitting EAggregate. Walk the declared
   bounds from left to right even when the indices are negative. *)
Definition indexAt (r : DeclRange) (n : N) :=
  if Z.leb (range_left r) (range_right r) then (range_left r + Z.of_N n)%Z
  else (range_left r - Z.of_N n)%Z.
Fixpoint operands (xs : ExprSeq) : list Expr :=
  match xs with ENil => [] | ECons x rest => x :: operands rest end.

Section Aggregate.
Context (d : TypedDesign).
Definition shapeOf := layoutOf d (List.length (type_table d)).
Definition SameLayout i j := exists h k l, HasLayout d h i l /\ HasLayout d k j l.
Definition range_dec : forall a b : DeclRange, {a=b}+{a<>b}.
Proof. decide equality; apply Z.eq_dec. Defined.
Definition layout_dec : forall a b : Layout, {a=b}+{a<>b}.
Proof. decide equality; auto using packed_dec, range_dec. Defined.
Definition sameLayoutb i j := match shapeOf i, shapeOf j with
  | Some a, Some b => if layout_dec a b then true else false
  | _, _ => false end.
Lemma sameLayoutb_sound i j : sameLayoutb i j = true -> SameLayout i j.
Proof.
  unfold sameLayoutb, shapeOf. destruct (layoutOf d (List.length (type_table d)) i) as [a|] eqn:A,
    (layoutOf d (List.length (type_table d)) j) as [b|] eqn:B; try discriminate.
  destruct (layout_dec a b); [subst b|discriminate]. intro _H.
  exists (List.length (type_table d)), (List.length (type_table d)), a.
  split; now apply layoutOf_sound.
Qed.

Definition ConstantOK i c := SameLayout i (constant_type c) /\
  exists h l, HasLayout d h i l /\ Fits l (constant_payload c).
Definition constantOKb i c := sameLayoutb i (constant_type c) &&
  match shapeOf i with Some l => fitsb l (constant_payload c) | None => false end.
Lemma constantOKb_sound i c : constantOKb i c = true -> ConstantOK i c.
Proof.
  unfold constantOKb, shapeOf. rewrite andb_true_iff. intros [M H].
  split; [now apply sameLayoutb_sound|]. destruct (layoutOf _ _ _) as [l|] eqn:E in H; [|discriminate].
  exists (List.length (type_table d)),l. split; [now apply layoutOf_sound|now apply fitsb_sound].
Qed.

(* Local placement checks consume the actual operand list, never an array
   allocated from an untrusted bound. Child expressions are checked separately. *)
Fixpoint ArraySlots r j n (ss : list AggregateSlot) (xs : list Expr) : Prop :=
  match ss,xs with
  | [],[] => n = extent r
  | ArrayElementSlot z :: tail,x :: rest => z = indexAt r n /\ SameLayout j (exprType x) /\
      ArraySlots r j (N.succ n) tail rest
  | _,_ => False end.
Fixpoint arraySlotsb r j n (ss : list AggregateSlot) (xs : list Expr) : bool :=
  match ss,xs with
  | [],[] => n =? extent r
  | ArrayElementSlot z :: tail,x :: rest => Z.eqb z (indexAt r n) && sameLayoutb j (exprType x) &&
      arraySlotsb r j (N.succ n) tail rest
  | _,_ => false end.
Lemma arraySlotsb_sound r j n ss xs : arraySlotsb r j n ss xs = true -> ArraySlots r j n ss xs.
Proof.
  revert n xs. induction ss as [|[f|z] ss IH]; intros n [|x xs]; cbn [arraySlotsb ArraySlots]; try discriminate.
  - apply N.eqb_eq.
  - rewrite !andb_true_iff, Z.eqb_eq. intros [[E L] R].
    split; [exact E|]. split; [now apply sameLayoutb_sound|now apply IH].
Qed.
Fixpoint FieldSlots k (fs : list FieldId) (ss : list AggregateSlot) (xs : list Expr) : Prop :=
  match fs,ss,xs with
  | [],[],[] => True
  | i :: ids,PackedFieldSlot j :: tail,x :: rest => i = j /\
      HasRow (field_table d) i (fun f => field_owner f = k /\ SameLayout (field_type f) (exprType x)) /\
      FieldSlots k ids tail rest
  | _,_,_ => False end.
Fixpoint fieldSlotsb k (fs : list FieldId) (ss : list AggregateSlot) (xs : list Expr) : bool :=
  match fs,ss,xs with
  | [],[],[] => true
  | i :: ids,PackedFieldSlot j :: tail,x :: rest =>
      if field_id_eq_dec i j then rowb field_id_eq_dec (field_table d) i (fun f =>
        if type_id_eq_dec (field_owner f) k then sameLayoutb (field_type f) (exprType x) else false) &&
        fieldSlotsb k ids tail rest else false
  | _,_,_ => false end.
Lemma fieldSlotsb_sound k fs ss xs : fieldSlotsb k fs ss xs = true -> FieldSlots k fs ss xs.
Proof.
  revert ss xs. induction fs as [|i fs IH]; intros [|[j|z] ss] [|x xs];
    cbn [fieldSlotsb FieldSlots]; try discriminate; try tauto.
  destruct (field_id_eq_dec i j); [|discriminate]. rewrite andb_true_iff. intros [F R].
  split; [assumption|]. split; [|now apply IH]. eapply rowb_sound; [|exact F].
  intros f H. cbn beta in H. destruct (type_id_eq_dec (field_owner f) k) in H; [|discriminate].
  split; [assumption|now apply sameLayoutb_sound].
Qed.
Definition PlacementOK i pl xs := placement_type pl = i /\ exists k ty,
  Underlying d i k ty /\ match ty with
  | TyPackedStruct _ fs _ => FieldSlots k (items fs) (placement_slots pl) (operands xs)
  | TyUnpackedArray r j | TyPackedArray r j _ => ArraySlots r j 0 (placement_slots pl) (operands xs)
  | _ => False end.
Definition placementOKb i pl xs := if type_id_eq_dec (placement_type pl) i then
  match resolve d i with
  | Some (k,TyPackedStruct _ fs _) => fieldSlotsb k (items fs) (placement_slots pl) (operands xs)
  | Some (_,TyUnpackedArray r j) | Some (_,TyPackedArray r j _) =>
      arraySlotsb r j 0 (placement_slots pl) (operands xs)
  | _ => false end else false.
Theorem placementOKb_sound i pl xs : placementOKb i pl xs = true -> PlacementOK i pl xs.
Proof.
  unfold placementOKb, resolve. destruct (type_id_eq_dec (placement_type pl) i); [|discriminate].
  destruct (underlying d (List.length (type_table d)) i) as [[k ty]|] eqn:E; [|discriminate]. intro H.
  split; [assumption|]. exists k,ty. split; [now apply underlying_sound in E|].
  destruct ty; try discriminate; auto using arraySlotsb_sound, fieldSlotsb_sound.
Qed.
End Aggregate.

(* IEEE §7.4.6: indexing removes one unpacked dimension; slicing retains
   it. Compare the complete element layout, not just its bit count. *)
Definition sliceCount (s : Selection) : option N := match s with
  | ElementIndex _ => None
  | FixedPart r => Some (extent r)
  | IndexedPartUp _ w | IndexedPartDown _ w => Some (N.pos w) end.
Definition ArrayResult (el : Layout) s (out : Layout) : Prop :=
  match sliceCount s with
  | None => out = el
  | Some n => exists r, out = Unpacked r el /\ extent r = n end.
Definition arrayResultb (el : Layout) s (out : Layout) :=
  match sliceCount s with
  | None => if layout_dec out el then true else false
  | Some n => match out with
    | Unpacked r q => if layout_dec q el then extent r =? n else false
    | _ => false end end.
Lemma arrayResultb_sound el s out : arrayResultb el s out = true -> ArrayResult el s out.
Proof.
  unfold arrayResultb, ArrayResult. destruct (sliceCount s) as [n|].
  - destruct out as [|r q]; [discriminate|]. destruct (layout_dec q el); [subst q|discriminate].
    intro E. exists r. split; [reflexivity|now apply N.eqb_eq].
  - destruct (layout_dec out el); congruence.
Qed.
