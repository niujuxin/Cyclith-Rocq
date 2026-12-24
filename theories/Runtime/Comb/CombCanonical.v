From Stdlib Require Import List Bool ZArith Classes.RelationClasses Sorting.Permutation Sorting.Sorted Sorting.Mergesort.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Spec.Storage.
Require Import Cyclith.Activation.Spec.Address.
Require Import Cyclith.Runtime.Comb.EffectTypes.
Require Import Cyclith.Runtime.Comb.CombSortKey.
Require Import Cyclith.Activation.Exec.Address.
Require Import Cyclith.Activation.Exec.Deposit.
Import ListNotations.

(* Sort whole groups, never the writes inside a group. The structural key
   includes layout and value, so malformed writes and empty groups require
   no special case. Sorting does not interpret, flatten, or coalesce lanes. *)
Module CombEffectOrder.
  Definition t := CombEffect.
  Definition leb (a b : t) := Pos.leb (combEffectKey (a : CombEffect)) (combEffectKey (b : CombEffect)).
  Lemma leb_total a b : leb a b = true \/ leb b a = true.
  Proof.
    unfold leb. destruct (Pos.leb (combEffectKey a) (combEffectKey b)) eqn:H; [now left |].
    right. apply Pos.leb_le. apply Pos.lt_le_incl. now apply Pos.leb_gt in H.
  Qed.
End CombEffectOrder.
Module CombEffectSort := Mergesort.Sort CombEffectOrder.

Definition canonicalEffects (es : list CombEffect) := CombEffectSort.sort es.

Theorem canonicalEffects_permutation es : Permutation es (canonicalEffects es).
Proof. apply CombEffectSort.Permuted_sort. Qed.

Lemma combEffectOrder_trans : Transitive (fun a b => CombEffectOrder.leb a b = true).
Proof.
  intros a b c; unfold CombEffectOrder.leb; rewrite !Pos.leb_le.
  apply Pos.le_trans.
Qed.
Lemma combEffectOrder_antisym a b :
  CombEffectOrder.leb a b = true -> CombEffectOrder.leb b a = true -> a = b.
Proof.
  unfold CombEffectOrder.leb; rewrite !Pos.leb_le; intros H K.
  apply combEffectKey_inj; now apply Pos.le_antisym.
Qed.

Lemma combSorted_unique xs ys :
  StronglySorted (fun a b => CombEffectOrder.leb a b = true) xs ->
  StronglySorted (fun a b => CombEffectOrder.leb a b = true) ys ->
  Permutation xs ys -> xs = ys.
Proof.
  intro S; revert ys; induction S as [|a xs S IH F]; intros ys T P.
  - now apply Permutation_nil in P.
  - destruct ys as [|b ys].
    { apply Permutation_sym, Permutation_nil in P; discriminate. }
    inversion T as [|? ? TS TF]; subst.
    assert (AB : CombEffectOrder.leb a b = true).
    { assert (In b (a :: xs)) as H by (eapply Permutation_in; [apply Permutation_sym; exact P | now left]).
      destruct H as [<- | H].
      - unfold CombEffectOrder.leb; apply Pos.leb_refl.
      - now apply (proj1 (Forall_forall _ _) F). }
    assert (BA : CombEffectOrder.leb b a = true).
    { assert (In a (b :: ys)) as H by (eapply Permutation_in; [exact P | now left]).
      destruct H as [<- | H].
      - unfold CombEffectOrder.leb; apply Pos.leb_refl.
      - now apply (proj1 (Forall_forall _ _) TF). }
    assert (a = b) by now apply combEffectOrder_antisym. subst b.
    f_equal. apply IH; [exact TS | now apply Permutation_cons_inv in P].
Qed.

(* Stronger than the admission-conditioned statement: this also fixes the
   order in which failures are encountered, for arbitrary input groups. *)
Theorem canonicalEffects_perm xs ys :
  Permutation xs ys -> canonicalEffects xs = canonicalEffects ys.
Proof.
  intro P; apply combSorted_unique.
  - apply CombEffectSort.StronglySorted_sort, combEffectOrder_trans.
  - apply CombEffectSort.StronglySorted_sort, combEffectOrder_trans.
  - eapply Permutation_trans; [apply Permutation_sym, canonicalEffects_permutation |].
    eapply Permutation_trans; [exact P | apply canonicalEffects_permutation].
Qed.

Corollary canonicalEffects_idempotent es :
  canonicalEffects (canonicalEffects es) = canonicalEffects es.
Proof. apply canonicalEffects_perm, Permutation_sym, canonicalEffects_permutation. Qed.

Lemma comb_forallb_permutation {A} (p : A -> bool) xs ys :
  Permutation xs ys -> forallb p xs = forallb p ys.
Proof.
  intro P; induction P; cbn; try congruence.
  - destruct (p x), (p y), (forallb p l); reflexivity.
Qed.
