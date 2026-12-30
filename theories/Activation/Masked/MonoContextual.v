Require Export Cyclith.Activation.Masked.MonoObservedCapture.
Import ListNotations.
Section Contextual.
Context (d : TypedDesign) (owner : InstanceId) (run : Runner).
Lemma contextual_expression e f x : ContextualStorageLe d e f ->
 SuccessLe eq (evalDemand d owner run e x) (evalDemand d owner run f x).
Proof.
 intro H; unfold evalDemand; apply observation_demand, observed_expression.
 exact (contextualStorage_observe d e f H).
Qed.
Lemma contextual_declaration e f i init : ContextualStorageLe d e f ->
 SuccessLe (ContextualStorageLe d) (declareLocal d owner run e i init)
 (declareLocal d owner run f i init).
Proof.
 intro H; unfold declareLocal.
 destruct (table_lookup symbol_id_eq_dec i (symbol_table d)); cbn [require next];
 try (intros z Z; discriminate).
 destruct (symbol_lifetime s).
 - destruct init; cbn; [intros z Z; discriminate|].
   intros z Z; inversion Z; subst; exists f; auto.
 - pose proof (contextualStorage_forget d e f i H) as F.
   destruct init as [x|]; cbn.
   + eapply success_bind; [apply contextual_expression; exact F|].
     intros a b EQ; subst b; intros z Z; inversion Z; subst;
     eexists; split; [reflexivity|exact (contextualStorage_bind d _ _ (LocalSlot i) a F)].
   + intros z Z; inversion Z; subst; eexists; split; [reflexivity|exact F].
Qed.
Lemma contextual_visit dims j e f : ContextualStorageLe d e f ->
 forall mid, visitPartial d dims j e = Some mid ->
 exists after, visitPartial d dims j f = Some after /\ ContextualStorageLe d mid after.
Proof.
 revert j e f; induction dims as [|dim tail IH]; intros j e f H mid M; cbn [visitPartial] in *.
 - inversion M; subst; exists f; auto.
 - destruct (iterator_symbol dim); [|eapply IH; eauto].
   destruct (table_lookup symbol_id_eq_dec s (symbol_table d)); try discriminate.
   destruct (packedAtb d (symbol_type s0)); try discriminate.
   eapply IH; [apply contextualStorage_bind; exact H|exact M].
Qed.
Lemma contextual_foreach dims : MonoProbe (ContextualStorageLe d) (eachTest d dims) (eachTest d dims).
Proof.
 intros j e f H; unfold eachTest; destruct (N.ltb j (visits dims)).
 - destruct (visitPartial d dims j e) eqn:M; cbn [require next]; try (intros z Z; discriminate).
   destruct (contextual_visit dims j e f H _ M) as [after [A O]].
   rewrite A; cbn; intros z Z; inversion Z; subst; eexists; split; [reflexivity|exact O].
 - intros z Z; inversion Z; subst; eexists; split; [reflexivity|exact I].
Qed.
Lemma contextual_write s kind : MonoCommand (ContextualStorageLe d)
 (fun e => issueWrite d owner run e s kind) (fun f => issueWrite d owner run f s kind).
Proof.
 intros e f H; unfold issueWrite.
 eapply success_bind; [apply observed_capture; exact (contextualStorage_observe d e f H)|].
 intros w z EQ; subst z; destruct kind.
 - eapply success_bind; [exact (contextualStorage_step d e f (ReplayStore (fst w) (snd w)) H)|].
   intros a b O; intros out X; inversion X; subst; eexists; split; [reflexivity|]; split; [exact O|reflexivity].
 - intros out X; inversion X; subst; eexists; split; [reflexivity|]; split; [exact H|reflexivity].
Qed.
End Contextual.
Print Assumptions contextual_declaration.
Print Assumptions contextual_visit.
Print Assumptions contextual_foreach.
Print Assumptions contextual_write.
