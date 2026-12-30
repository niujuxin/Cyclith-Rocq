Require Export Cyclith.Activation.Masked.MonoObservedExpression.
Import ListNotations.
Section Capture.
Context (d : TypedDesign) (owner : InstanceId) (run : Runner) (e f : PartialEnv).
Context (extension : StorageObservationLe e f).
Lemma observed_demand_expression x : SuccessLe eq
 (evalDemand d owner run e x) (evalDemand d owner run f x).
Proof. unfold evalDemand; apply observation_demand, observed_expression; exact extension. Qed.
Lemma observed_target :
 (forall x, SuccessLe eq (resolvePartialTarget d owner run e x) (resolvePartialTarget d owner run f x)) /\
 (forall xs, SuccessLe eq (resolvePartialTargets d owner run e xs) (resolvePartialTargets d owner run f xs)).
Proof.
 apply LValue_all_ind; intros; cbn [resolvePartialTarget resolvePartialTargets];
 try match goal with |- context[require (shapeOf d ?t)] =>
 destruct (shapeOf d t); cbn [require next]; [|intros z Z; discriminate] end.
 - apply success_equal.
 - eapply success_bind; [exact H|]; intros aa bb EQ; subst bb.
   eapply success_bind; [apply observed_expression; exact extension|]; intros u v EQ; subst v.
   apply success_equal.
 - eapply success_bind; [exact H|]; intros aa bb EQ; subst bb; apply success_equal.
 - eapply success_bind; [exact H|]; intros aa bb EQ; subst bb; apply success_equal.
 - apply success_equal.
 - eapply success_bind; [exact H|]; intros aa bb EQ; subst bb.
   eapply success_bind; [exact H0|]; intros u v EQ; subst v; apply success_equal.
Qed.
Lemma observed_address :
 (forall a, ObservationLe (readAddressPartial e a) (readAddressPartial f a)) /\
 (forall xs, SuccessLe eq (readAddressesPartial e xs) (readAddressesPartial f xs)).
Proof.
 apply mono_addresses_all; intros; cbn [readAddressPartial readAddressesPartial].
 - apply observation_checked, extension.
 - apply observation_checked, observation_project; exact H.
 - apply observation_checked; eapply observation_bind; [exact H|].
   intro vs; apply observation_refl.
 - apply success_equal.
 - repeat rewrite mono_next_assoc.
   match goal with |- SuccessLe _ (next ?rr (fun p => next (demand p) ?kk))
     (next ?ss (fun q => next (demand q) ?ll)) =>
     rewrite <- (mono_next_assoc rr demand kk), <- (mono_next_assoc ss demand ll) end.
   eapply success_bind; [apply observation_demand; exact H|].
   intros aa bb EQ; subst bb; eapply success_bind; [exact H0|].
   intros vs ws EQ; subst ws; apply success_equal.
Qed.
Lemma observed_readAddress a : SuccessLe eq (readAddress e a) (readAddress f a).
Proof. unfold readAddress; apply observation_demand, observed_address. Qed.
Lemma observed_cast cv old other : SuccessLe eq old other ->
 SuccessLe eq (castResult d cv old) (castResult d cv other).
Proof.
 intro O; unfold castResult; eapply success_bind; [apply success_equal|].
 intros l ll EQ; subst ll; repeat rewrite mono_next_assoc; eapply success_bind; [exact O|].
 intros aa bb EQ; subst bb; apply success_equal.
Qed.
Lemma observed_captured old other x : SuccessLe eq old other ->
 SuccessLe eq (runCaptured d old x) (runCaptured d other x).
Proof. intro O; induction x; cbn; [exact O|apply observed_cast; exact IHx]. Qed.
Lemma observed_compound old other ctx : SuccessLe eq old other -> SuccessLe eq
 (runCompound d owner run e old ctx) (runCompound d owner run f other ctx).
Proof.
 intro O; induction ctx; cbn [runCompound].
 - unfold atType; destruct (shapeOf d (result_type ann)); cbn [require next];
   try (intros z Z; discriminate).
   eapply success_bind.
   + eapply success_bind; [apply observed_captured; exact O|].
     intros aa bb EQ; subst bb.
     eapply success_bind; [apply success_equal|]; intros aa1 bb1 EQ; subst bb1.
     eapply success_bind; [apply success_equal|]; intros aa2 bb2 EQ; subst bb2.
     eapply success_bind; [apply observed_demand_expression; exact extension|].
     intros aa3 bb3 EQ; subst bb3; apply success_equal.
   + intros aa bb EQ; subst bb; apply success_equal.
 - apply observed_cast; exact IHctx.
Qed.
Lemma observed_rhs a rhs : SuccessLe eq
 (runRhs d owner run e a rhs) (runRhs d owner run f a rhs).
Proof.
 destruct rhs; cbn [runRhs].
 - apply observed_demand_expression; exact extension.
 - apply observed_compound, observed_readAddress.
Qed.
Lemma observed_update a op : SuccessLe eq
 (runUpdate e a op) (runUpdate f a op).
Proof.
 unfold runUpdate; eapply success_bind; [apply observed_readAddress|].
 intros aa bb EQ; subst bb; apply success_equal.
Qed.
Lemma observed_capture s : SuccessLe eq
 (capturePartialWrite d owner run e s) (capturePartialWrite d owner run f s).
Proof.
 destruct s; cbn [capturePartialWrite]; try (intros z Z; discriminate).
 - eapply success_bind; [apply observed_target|]; intros aa bb EQ; subst bb.
   eapply success_bind; [apply observed_rhs|]; intros aa1 bb1 EQ; subst bb1; apply success_equal.
 - eapply success_bind; [apply observed_target|]; intros aa bb EQ; subst bb.
   eapply success_bind; [apply observed_update|]; intros aa1 bb1 EQ; subst bb1; apply success_equal.
Qed.
End Capture.
Print Assumptions observed_capture.
