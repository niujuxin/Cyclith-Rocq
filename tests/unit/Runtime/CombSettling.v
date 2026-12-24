Require Import Cyclith.Runtime.Comb.CombSettling.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Exec.Operands.
From Stdlib Require Import List.
Import ListNotations.

Example invalid_dominates :
  hardErrors [Exhausted; Unsafe; Done emptyTree; Missing; Invalid] = 3.
Proof. reflexivity. Qed.

Section MergePriority.
Context (Effect : Type) (rt : EffectRuntime.Runtime Effect)
  (snapshot : HMap) (a b : Effect).
Example conflicting_patches_with_unsafe :
  runtime_merge rt snapshot [a;b] = Invalid ->
  finishRound rt snapshot [Done a; Unsafe; Done b] = Invalid.
Proof. intro M. apply finishRound_merge_invalid. exact M. Qed.
Example conflicting_patches_with_exhausted :
  runtime_merge rt snapshot [a;b] = Invalid ->
  finishRound rt snapshot [Done a; Done b; Exhausted] = Invalid.
Proof. intro M. apply finishRound_merge_invalid. exact M. Qed.
End MergePriority.

Section MergeFailures.
Context (Effect : Type) (rt : EffectRuntime.Runtime Effect) (snapshot : HMap).
Example merge_missing_preserved :
  runtime_merge rt snapshot [] = Missing -> finishRound rt snapshot [] = Missing.
Proof. intro M. unfold finishRound, finishEffects. simpl. now rewrite M. Qed.
Example driver_unsafe_dominates_merge_exhausted :
  runtime_merge rt snapshot [] = Exhausted ->
  finishRound rt snapshot [Unsafe] = Unsafe.
Proof. intro M. unfold finishRound, finishEffects. simpl. now rewrite M. Qed.
Example merge_unsafe_dominates_driver_exhausted :
  runtime_merge rt snapshot [] = Unsafe ->
  finishRound rt snapshot [Exhausted] = Unsafe.
Proof. intro M. unfold finishRound, finishEffects. simpl. now rewrite M. Qed.
End MergeFailures.
Example unsafe_dominates :
  hardErrors [Missing; Exhausted; Unsafe; Done emptyTree] = 2.
Proof. reflexivity. Qed.
Example exhausted_is_hard :
  hardErrors [Done emptyTree; Missing; Exhausted] = 1.
Proof. reflexivity. Qed.
Example missing_is_deferred :
  hardErrors [Done emptyTree; Missing] = 0 /\
  pending [Done emptyTree; Missing] = true /\
  effects [Done emptyTree; Missing; Invalid] = [emptyTree].
Proof. repeat split; reflexivity. Qed.
Example missing_does_not_hide_later_invalid :
  hardErrors [Missing; @Invalid HMap] = 3.
Proof. reflexivity. Qed.
Example exhausted_does_not_hide_later_invalid :
  hardErrors [Exhausted; @Invalid HMap] = 3.
Proof. reflexivity. Qed.
