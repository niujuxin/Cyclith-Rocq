From Stdlib Require Import List ListDec Bool FMapPositive Sorting.Permutation.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Exec.Value.
Require Import Cyclith.Activation.Exec.Operands.
Require Import Cyclith.Activation.Exec.Region.
Require Import Cyclith.Activation.Exec.Prepare.
Require Import Cyclith.Activation.Spec.Deposit.
Require Import Cyclith.Activation.Exec.SzBits.
Require Import Cyclith.Activation.Spec.Address.
Require Import Cyclith.Runtime.Comb.EffectTypes.
Require Import Cyclith.Runtime.Comb.CombCanonical.
Require Import Cyclith.Runtime.Comb.CombSettling.
Import ListNotations.

Fixpoint updateAt (path : list InstanceId) (f : HMap -> Result HMap) (tree : HMap) : Result HMap :=
  match path with
  | [] => f tree
  | i :: rest => take sub <- require (child tree i);
      take after <- updateAt rest f sub; Done (install tree i after)
  end.
Definition writeSegments w :=
  take pieces <- prepare (write_address w) (write_value w); Done (map region pieces).
Definition writesApart a b :=
  if list_eq_dec instance_id_eq_dec (write_path a) (write_path b) then
    match writeSegments a, writeSegments b with
    | Done xs, Done ys => forallb (fun x => forallb (apartb x) ys) xs
    | _, _ => false end
  else true.
Definition effectsApart xs ys := forallb (fun x => forallb (writesApart x) ys) xs.
Fixpoint disjointEffects (es : list CombEffect) := match es with
  | [] => true
  | e :: rest => forallb (effectsApart e) rest && disjointEffects rest end.

(* Pairwise disjointness on precomputed segment groups (already grouped by path). *)
Definition segGroupsApart (xs ys : list Segment) : bool :=
  forallb (fun x => forallb (apartb x) ys) xs.
Fixpoint disjointSegGroups (gs : list (list Segment)) : bool :=
  match gs with
  | [] => true
  | g :: rest => forallb (segGroupsApart g) rest && disjointSegGroups rest
  end.

Definition szDecision (a b : SzBits) : {a = b} + {a <> b}.
Proof.
  destruct a as [wa va], b as [wb vb].
  destruct (Pos.eq_dec wa wb) as [->|N]; [|right; congruence].
  destruct (Z.eq_dec (Zmod.unsigned va) (Zmod.unsigned vb)) as [E|N].
  - left. apply Zmod.unsigned_inj in E. now subst.
  - right. intro E. apply N. exact (f_equal (fun x => Zmod.unsigned (szValue x)) E).
Defined.
Fixpoint valueDecision (a b : Value) : {a = b} + {a <> b}.
Proof. decide equality; [apply szDecision|apply list_eq_dec; exact valueDecision]. Defined.

Lemma comb_forallb_exchange {A B} (p : A -> B -> bool) xs ys :
  forallb (fun x => forallb (p x) ys) xs =
  forallb (fun y => forallb (fun x => p x y) xs) ys.
Proof.
  induction xs as [|x xs IH]; cbn.
  - symmetry; apply forallb_forall; auto.
  - rewrite IH. clear IH. induction ys; cbn; auto. rewrite <- IHys.
    destruct (p x a), (forallb (fun x => p x a) xs), (forallb (p x) ys),
      (forallb (fun y => forallb (fun x => p x y) xs) ys); reflexivity.
Qed.
Lemma comb_apartb_sym a b : apartb a b = apartb b a.
Proof.
  unfold apartb, sameLeaf.
  assert (S : sameSlot (slot (leaf a)) (slot (leaf b)) =
              sameSlot (slot (leaf b)) (slot (leaf a))).
  { unfold sameSlot. destruct (slot (leaf a)), (slot (leaf b)); try reflexivity;
      repeat destruct symbol_id_eq_dec; subst; congruence. }
  rewrite S.
  destruct (list_eq_dec Nat.eq_dec (positions (leaf a)) (positions (leaf b))),
    (list_eq_dec Nat.eq_dec (positions (leaf b)) (positions (leaf a))); try congruence;
    destruct (sameSlot (slot (leaf b)) (slot (leaf a))),
      (Z.leb (bitLimit a) (startBit b)), (Z.leb (bitLimit b) (startBit a)); reflexivity.
Qed.
Lemma comb_forallb_ext {A} (f g : A -> bool) xs :
  (forall x, f x = g x) -> forallb f xs = forallb g xs.
Proof. intro H; induction xs; cbn; [reflexivity | now rewrite H, IHxs]. Qed.
Lemma comb_writesApart_sym a b : writesApart a b = writesApart b a.
Proof.
  unfold writesApart.
  destruct (list_eq_dec instance_id_eq_dec (write_path a) (write_path b)),
    (list_eq_dec instance_id_eq_dec (write_path b) (write_path a)); try congruence; auto.
  destruct (writeSegments a), (writeSegments b); try reflexivity.
  rewrite comb_forallb_exchange. apply comb_forallb_ext; intro y.
  apply comb_forallb_ext; intro x; apply comb_apartb_sym.
Qed.
Lemma comb_effectsApart_sym a b : effectsApart a b = effectsApart b a.
Proof.
  unfold effectsApart. rewrite comb_forallb_exchange.
  apply comb_forallb_ext; intro y; apply comb_forallb_ext; intro x; apply comb_writesApart_sym.
Qed.
Theorem disjointEffects_permutation xs ys :
  Permutation xs ys -> disjointEffects xs = disjointEffects ys.
Proof.
  intro P; induction P.
  - reflexivity.
  - cbn. rewrite IHP. f_equal. apply comb_forallb_permutation; exact P.
  - cbn [disjointEffects forallb].
    assert (S : effectsApart x y = effectsApart y x) by apply comb_effectsApart_sym.
    rewrite S.
    destruct (effectsApart y x), (forallb (effectsApart x) l),
      (forallb (effectsApart y) l), (disjointEffects l); reflexivity.
  - now transitivity (disjointEffects l').
Qed.
