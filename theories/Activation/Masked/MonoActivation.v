Require Export Cyclith.Activation.Masked.MonoContextual.
Require Export Cyclith.Activation.Masked.MonoObservedControl.
Import ListNotations.
Theorem contextual_primitives d owner run : MonoPrimitives (ContextualStorageLe d) d owner run.
Proof.
 constructor.
 - intros e f x H; apply contextual_expression; exact H.
 - intros e f i init H; apply contextual_declaration; exact H.
 - intros s kind; apply contextual_write.
 - intros e f sel q cs fallback found H; apply observed_choice.
   exact (contextualStorage_observe d e f H).
 - intro dims; apply contextual_foreach.
Qed.
Theorem contextual_statement_success d owner height s :
 MonoCommand (ContextualStorageLe d) (runStmtPartial d owner height s)
 (runStmtPartial d owner height s).
Proof. apply runStmt_success_mono; intro n; apply contextual_primitives. Qed.
Theorem contextual_activation_success d height proc e f after bs ns :
 ContextualStorageLe d e f -> activate d height proc e = Done (after,bs,ns) ->
 exists after', activate d height proc f = Done (after',bs,ns) /\ ContextualStorageLe d after after'.
Proof.
 intros H A.
 destruct (activate_success_mono (ContextualStorageLe d) d height proc
 (contextualStorage_fresh d) (fun n => contextual_primitives d (process_owner proc) _)
 e f H _ A) as [[[after' bs'] ns'] [B [L [W V]]]].
 cbn in L,W,V; subst; exists after'; auto.
Qed.
Print Assumptions contextual_primitives.
Print Assumptions contextual_statement_success.
Print Assumptions contextual_activation_success.
