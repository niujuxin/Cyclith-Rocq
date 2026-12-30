Require Export Cyclith.Activation.Masked.MonoObservedCapture.
Import ListNotations.
Section Control.
Context (d : TypedDesign) (owner : InstanceId) (run : Runner) (e f : PartialEnv).
Context (extension : StorageObservationLe e f).
Lemma observed_label mode a l : SuccessLe eq
 (runLabel d owner run e mode a l) (runLabel d owner run f mode a l).
Proof.
 destruct mode,l; cbn [runLabel]; try apply success_equal.
 eapply success_bind; [apply observed_demand_expression; exact extension|].
 intros x y EQ; subst y; apply success_equal.
Qed.
Lemma observed_item mode a ls : SuccessLe eq
 (runItem d owner run e mode a ls) (runItem d owner run f mode a ls).
Proof.
 induction ls; cbn [runItem]; [apply success_equal|].
 eapply success_bind; [apply observed_label|].
 intros x y EQ; subst y; destruct x; [apply success_equal|exact IHls].
Qed.
Lemma observed_test selector t : SuccessLe eq
 (runTest d owner run e selector t) (runTest d owner run f selector t).
Proof.
 destruct selector as [[mode a]|],t; cbn [runTest]; try apply success_equal.
 - apply observed_item.
 - eapply success_bind; [apply observed_demand_expression; exact extension|].
   intros x y EQ; subst y; apply success_equal.
Qed.
Lemma observed_choice selector q xs fallback found : SuccessLe eq
 (choosePartial d owner run e selector q xs fallback found)
 (choosePartial d owner run f selector q xs fallback found).
Proof.
 revert found; induction xs as [|[t s] xs IH]; intro found; cbn [choosePartial].
 - apply success_equal.
 - eapply success_bind; [apply observed_test|].
   intros x y EQ; subst y; destruct x.
   + destruct (exclusive q); [destruct found; [apply success_equal|apply IH]|apply success_equal].
   + apply IH.
Qed.
End Control.
Print Assumptions observed_choice.
