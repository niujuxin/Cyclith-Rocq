Require Export Cyclith.Activation.Masked.MonoCapture.
Import ListNotations.
Section Control.
Context (d : TypedDesign) (owner : InstanceId) (run : Runner) (e f : PartialEnv).
Context (extension : StableInformation e f).
Lemma label_information mode a l : SuccessLe eq
 (runLabel d owner run e mode a l) (runLabel d owner run f mode a l).
Proof.
 destruct mode,l; cbn [runLabel]; try apply success_equal.
 eapply success_bind; [apply evalDemand_information; exact extension|].
 intros x y EQ; subst y; apply success_equal.
Qed.
Lemma item_information mode a ls : SuccessLe eq
 (runItem d owner run e mode a ls) (runItem d owner run f mode a ls).
Proof.
 induction ls; cbn [runItem]; [apply success_equal|].
 eapply success_bind; [apply label_information|].
 intros x y EQ; subst y; destruct x; [apply success_equal|exact IHls].
Qed.
Lemma test_information selector t : SuccessLe eq
 (runTest d owner run e selector t) (runTest d owner run f selector t).
Proof.
 destruct selector as [[mode a]|],t; cbn [runTest]; try apply success_equal.
 - apply item_information.
 - eapply success_bind; [apply evalDemand_information; exact extension|].
   intros x y EQ; subst y; apply success_equal.
Qed.
Lemma choice_information selector q xs fallback found : SuccessLe eq
 (choosePartial d owner run e selector q xs fallback found)
 (choosePartial d owner run f selector q xs fallback found).
Proof.
 revert found; induction xs as [|[t s] xs IH]; intro found; cbn [choosePartial].
 - apply success_equal.
 - eapply success_bind; [apply test_information|].
   intros x y EQ; subst y; destruct x.
   + destruct (exclusive q); [destruct found; [apply success_equal|apply IH]|apply success_equal].
   + apply IH.
Qed.
End Control.
Print Assumptions choice_information.

(* The expression and control fields are discharged by executable induction.
   Only state-mutating primitives remain in this assembly lemma. *)
Theorem stable_mono_primitives d owner run
 (declarations : forall e f i init, StableInformation e f ->
   SuccessLe StableInformation (declareLocal d owner run e i init)
     (declareLocal d owner run f i init))
 (writes : forall s kind, MonoCommand StableInformation
   (fun e => issueWrite d owner run e s kind)
   (fun f => issueWrite d owner run f s kind))
 (foreaches : forall dims, MonoProbe StableInformation
   (eachTest d dims) (eachTest d dims)) :
 MonoPrimitives StableInformation d owner run.
Proof.
 constructor.
 - intros e f x H; apply evalDemand_information; exact H.
 - exact declarations.
 - exact writes.
 - intros e f sel q cs fallback found H; apply choice_information; exact H.
 - exact foreaches.
Qed.
Print Assumptions stable_mono_primitives.
