From Stdlib Require Import List ListDec Bool FMapPositive Sorting.Permutation.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Exec.Value.
Require Import Cyclith.Activation.Exec.Operands.
Require Import Cyclith.Activation.Exec.Address.
Require Import Cyclith.Activation.Exec.Deposit.
Require Import Cyclith.Activation.Spec.Deposit.
Require Import Cyclith.Activation.Exec.Output.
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
Definition applyWrite tree w := updateAt (write_path w)
  (fun node => take after <- store (enter node) (write_address w) (write_value w);
      Done (save node after)) tree.
Fixpoint applyEffect tree (ws : CombEffect) := match ws with
  | [] => Done tree
  | w :: rest => take mid <- applyWrite tree w; applyEffect mid rest end.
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

Definition published tree w := match write_address w with
  | RootAt _ (InstanceSlot k) => match descend (write_path w) tree with
    | Some node => match lookup (enter node) (InstanceSlot k) with
      | Some v => if valueDecision v (write_value w) then true else false
      | None => false end
    | None => false end
  | _ => true end.
Definition publishEffects snapshot ws :=
  take after <- applyEffect snapshot ws;
  if forallb (published after) ws then Done after else Invalid.
Definition mergeEffects snapshot es :=
  let es := canonicalEffects es in
  if disjointEffects es then
    match hardErrors (map (applyWrite snapshot) (concat es)) with
    | O => publishEffects snapshot (concat es)
    | rank => raiseHard rank end
  else Invalid.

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

Theorem mergeEffects_permutation snapshot xs ys :
  Permutation xs ys -> mergeEffects snapshot xs = mergeEffects snapshot ys.
Proof.
  intro P. unfold mergeEffects. rewrite (canonicalEffects_perm _ _ P).
  reflexivity.
Qed.

Corollary mergeEffects_error_permutation snapshot xs ys :
  Permutation xs ys ->
  hardRank (mergeEffects snapshot xs) = hardRank (mergeEffects snapshot ys).
Proof. intro P. now rewrite (mergeEffects_permutation _ _ _ P). Qed.

Theorem mergeEffects_publications snapshot es after :
  mergeEffects snapshot es = Done after ->
  exists ws, Permutation (concat es) ws /\
    applyEffect snapshot ws = Done after /\ forallb (published after) ws = true.
Proof.
  unfold mergeEffects. remember (canonicalEffects es) as ces.
  destruct (disjointEffects ces); [|discriminate].
  destruct (hardErrors (map (applyWrite snapshot) (concat ces))) as [|[|[|n]]];
    try discriminate.
  unfold publishEffects. destruct (applyEffect snapshot (concat ces)) eqn:A;
    cbn; try discriminate.
  destruct (forallb (published h) (concat ces)) eqn:P; try discriminate.
  intro E. injection E as E. subst after. exists (concat ces).
  split; [|auto]. subst ces. apply Permutation_flat_map, canonicalEffects_permutation.
Qed.
