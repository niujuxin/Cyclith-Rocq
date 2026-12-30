Require Export Cyclith.Activation.Masked.MonoExpression.
Import ListNotations.
Scheme mono_address_ind := Induction for Address Sort Prop
 with mono_addresses_ind := Induction for Addresses Sort Prop.
Combined Scheme mono_addresses_all from mono_address_ind, mono_addresses_ind.
Section Capture.
Context (d : TypedDesign) (owner : InstanceId) (run : Runner) (e f : PartialEnv).
Context (extension : StableInformation e f).
Lemma target_information :
 (forall x, SuccessLe eq (resolvePartialTarget d owner run e x) (resolvePartialTarget d owner run f x)) /\
 (forall xs, SuccessLe eq (resolvePartialTargets d owner run e xs) (resolvePartialTargets d owner run f xs)).
Proof.
 apply LValue_all_ind; intros; cbn [resolvePartialTarget resolvePartialTargets];
 try match goal with |- context[require (shapeOf d ?t)] =>
 destruct (shapeOf d t); cbn [require next]; [|intros z Z; discriminate] end.
 - apply success_equal.
 - eapply success_bind; [exact H|]; intros aa bb EQ; subst bb.
   eapply success_bind; [apply expression_information; exact extension|]; intros u v EQ; subst v.
   apply success_equal.
 - eapply success_bind; [exact H|]; intros aa bb EQ; subst bb; apply success_equal.
 - eapply success_bind; [exact H|]; intros aa bb EQ; subst bb; apply success_equal.
 - apply success_equal.
 - eapply success_bind; [exact H|]; intros aa bb EQ; subst bb.
   eapply success_bind; [exact H0|]; intros u v EQ; subst v; apply success_equal.
Qed.
Lemma address_information :
 (forall a, SuccessLe ValueInformation (readAddressPartial e a) (readAddressPartial f a)) /\
 (forall xs, SuccessLe eq (readAddressesPartial e xs) (readAddressesPartial f xs)).
Proof.
 apply mono_addresses_all; intros; cbn [readAddressPartial readAddressesPartial].
 - eapply success_bind; [apply lookup_information; exact extension|].
   intros p q PQ; apply checked_information; exact PQ.
 - eapply success_bind.
   + eapply success_bind; [exact H|]; intros p q PQ; apply project_information; exact PQ.
   + intros p q PQ; apply checked_information; exact PQ.
 - eapply success_bind.
   + eapply success_bind; [exact H|]; intros vs ws EQ; subst ws.
     eapply success_bind; [apply success_equal|]; intros aa bb EQ; subst bb.
     intros z Z; inversion Z; subst; eexists; split; [reflexivity|apply valueInformation_refl].
   + intros p q PQ; apply checked_information; exact PQ.
 - apply success_equal.
 - eapply success_bind; [exact H|]; intros p q PQ.
   eapply success_bind; [apply demand_information; exact PQ|]; intros aa bb EQ; subst bb.
   eapply success_bind; [exact H0|]; intros vs ws EQ; subst ws; apply success_equal.
Qed.
Lemma readAddress_information a : SuccessLe eq (readAddress e a) (readAddress f a).
Proof.
 unfold readAddress; eapply success_bind; [apply address_information|].
 intros p q PQ; apply demand_information; exact PQ.
Qed.
Lemma cast_information cv old other : SuccessLe eq old other ->
 SuccessLe eq (castResult d cv old) (castResult d cv other).
Proof.
 intro O; unfold castResult; eapply success_bind; [apply success_equal|].
 intros l ll EQ; subst ll; repeat rewrite mono_next_assoc; eapply success_bind; [exact O|].
 intros aa bb EQ; subst bb; apply success_equal.
Qed.
Lemma captured_information old other x : SuccessLe eq old other ->
 SuccessLe eq (runCaptured d old x) (runCaptured d other x).
Proof. intro O; induction x; cbn; [exact O|apply cast_information; exact IHx]. Qed.
Lemma compound_information old other ctx : SuccessLe eq old other -> SuccessLe eq
 (runCompound d owner run e old ctx) (runCompound d owner run f other ctx).
Proof.
 intro O; induction ctx; cbn [runCompound].
 - unfold atType; destruct (shapeOf d (result_type ann)); cbn [require next];
   try (intros z Z; discriminate).
   eapply success_bind.
   + eapply success_bind; [apply captured_information; exact O|].
     intros aa bb EQ; subst bb.
     eapply success_bind; [apply success_equal|]; intros aa1 bb1 EQ; subst bb1.
     eapply success_bind; [apply success_equal|]; intros aa2 bb2 EQ; subst bb2.
     eapply success_bind; [apply evalDemand_information; exact extension|].
     intros aa3 bb3 EQ; subst bb3; apply success_equal.
   + intros aa bb EQ; subst bb; apply success_equal.
 - apply cast_information; exact IHctx.
Qed.
Lemma rhs_information a rhs : SuccessLe eq
 (runRhs d owner run e a rhs) (runRhs d owner run f a rhs).
Proof.
 destruct rhs; cbn [runRhs].
 - apply evalDemand_information; exact extension.
 - apply compound_information, readAddress_information.
Qed.
Lemma update_information a op : SuccessLe eq
 (runUpdate e a op) (runUpdate f a op).
Proof.
 unfold runUpdate; eapply success_bind; [apply readAddress_information|].
 intros aa bb EQ; subst bb; apply success_equal.
Qed.
Lemma capture_information s : SuccessLe eq
 (capturePartialWrite d owner run e s) (capturePartialWrite d owner run f s).
Proof.
 destruct s; cbn [capturePartialWrite]; try (intros z Z; discriminate).
 - eapply success_bind; [apply target_information|]; intros aa bb EQ; subst bb.
   eapply success_bind; [apply rhs_information|]; intros aa1 bb1 EQ; subst bb1; apply success_equal.
 - eapply success_bind; [apply target_information|]; intros aa bb EQ; subst bb.
   eapply success_bind; [apply update_information|]; intros aa1 bb1 EQ; subst bb1; apply success_equal.
Qed.
End Capture.
Print Assumptions target_information.
Print Assumptions address_information.
Print Assumptions compound_information.
Print Assumptions capture_information.
