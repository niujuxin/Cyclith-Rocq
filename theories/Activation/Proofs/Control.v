Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap Cyclith.Activation.Exec.Operands Cyclith.Activation.Exec.Eval Cyclith.Activation.Exec.Control.
Require Import Cyclith.Activation.Spec.Bits Cyclith.Activation.Spec.Operators Cyclith.Activation.Spec.Eval Cyclith.Activation.Spec.Control Cyclith.Activation.Spec.Claims.
Require Import Cyclith.Activation.Proofs.Operands Cyclith.Activation.Proofs.Eval.
Import ListNotations.
Section Exact.
Context (d : TypedDesign) (owner : InstanceId) (R : Body) (run : Runner)
  (H : forall f env result, run f env = Done result <-> R f env result) (e : Env).
Lemma label_exact mode a l b : runLabel d owner run e mode a l = Done b <->
  LabelMatches d owner R e mode a l b.
Proof.
  destruct mode,l; cbn [runLabel LabelMatches]; try solve [split; [discriminate|contradiction]].
  - rewrite packed_next. apply ex_iff_morphism. intro y. now rewrite (expression_exact _ _ _ _ _ _ _ H),done_eq.
  - apply done_eq.
Qed.
Lemma item_exact mode a ls b : runItem d owner run e mode a ls = Done b <->
  ItemMatches d owner R e mode a ls b.
Proof.
  induction ls as [|l tail IH]; cbn [runItem ItemMatches]; [apply done_eq|].
  rewrite next_done. apply ex_iff_morphism. intros []; rewrite label_exact; apply same_left; auto using done_eq.
Qed.
Lemma test_exact sel t b : runTest d owner run e sel t = Done b <-> Matches d owner R e sel t b.
Proof.
  destruct sel as [[m a]|],t; cbn [runTest Matches]; try solve [split; [discriminate|contradiction]].
  - apply item_exact.
  - rewrite packed_next. apply ex_iff_morphism. intro y. now rewrite (expression_exact _ _ _ _ _ _ _ H),done_eq.
Qed.
Lemma choose_exact sel q xs fallback found result :
  choose d owner run e sel q xs fallback found = Done result <->
  Selects d owner R e sel q xs fallback found result.
Proof.
  revert found. induction xs as [|[t s] tail IH]; intro found; cbn [choose Selects].
  - destruct found,fallback; try apply done_eq. destruct (totalChoice q);
      [split; [discriminate|intros [D _]; discriminate]|rewrite done_eq; tauto].
  - rewrite next_done. apply ex_iff_morphism. intros []; rewrite test_exact; apply same_left; [|apply IH].
    destruct (exclusive q); [destruct found; [split; [discriminate|contradiction]|apply IH]|apply done_eq].
Qed.
End Exact.
Theorem choice_exact : ChoiceExact.
Proof. unfold ChoiceExact. intros. now apply choose_exact. Qed.
