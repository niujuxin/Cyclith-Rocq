Require Export Cyclith.Activation.Masked.MonoObservation.
Import ListNotations.
Section Expressions.
Context (d : TypedDesign) (owner : InstanceId) (run : Runner) (e f : PartialEnv).
Context (extension : StorageObservationLe e f).
Ltac observed_common :=
 repeat rewrite mono_next_assoc;
 eapply observation_bind; [apply success_equal|];
 let a := fresh "a" in intro a; cbn [next].
Ltac observed_demand H :=
 repeat rewrite mono_next_assoc;
 match goal with
 | |- ObservationLe (next ?rr (fun p => next (demand p) ?kk))
                     (next ?ss (fun q => next (demand q) ?ll)) =>
 rewrite <- (mono_next_assoc rr demand kk), <- (mono_next_assoc ss demand ll)
 end;
 eapply observation_bind; [apply observation_demand; exact H|];
 let a := fresh "a" in intro a; cbn [next].
Theorem observed_expression :
 (forall x, ObservationLe (evalPartial d owner run e x) (evalPartial d owner run f x)) /\
 (forall xs, SuccessLe eq (runArgs d owner run e xs) (runArgs d owner run f xs)) /\
 (forall s, SuccessLe eq (runWindow d owner run e s) (runWindow d owner run f s)).
Proof.
 apply Expr_all_ind; intros; cbn [evalPartial runArgs runWindow];
 try match goal with |- context[require (shapeOf d ?t)] =>
 destruct (shapeOf d t) as [l|] eqn:SH; cbn [require next];
 [apply observation_checked|apply observation_refl] end.
 - apply observation_refl.
 - destruct (table_lookup symbol_id_eq_dec symbol (symbol_table d)); cbn [require next]; try apply observation_refl.
   destruct (static_value s); cbn [next]; [apply observation_refl|].
   destruct (slotOf owner symbol s); cbn [require next]; [apply extension|apply observation_refl].
 - observed_demand H; observed_common; observed_common; apply observation_refl.
 - observed_demand H; observed_common; apply observation_refl.
 - observed_demand H; observed_common.
   destruct (short op a0); cbn [next]; [apply observation_refl|].
   observed_common; observed_demand H0; observed_common; observed_common; apply observation_refl.
 - observed_demand H; observed_common; destruct (nonzero a0); assumption.
 - eapply observation_bind; [exact H|]; intro vs; apply observation_refl.
 - observed_demand H; observed_common; apply observation_refl.
 - repeat rewrite mono_next_assoc.
   rewrite <- (mono_next_assoc _ (selectBase (storageRooted base)) _),
           <- (mono_next_assoc _ (selectBase (storageRooted base)) _).
   eapply observation_interleave; [exact H0|].
   intro w.
   destruct (locate d (exprType base)
     (match shapeOf d (exprType base) with Some bl => bl | None => l end) w) eqn:L;
     cbn [next].
   1: { apply observation_project, observation_select; exact H. }
   all: apply observation_impossible; intros p P; destruct (evalPartial d owner run e base);
     cbn in P; try discriminate; destruct (selectBase (storageRooted base) p0); discriminate.
 - repeat rewrite mono_next_assoc.
   rewrite <- (mono_next_assoc _ (selectBase (storageRooted base)) _),
           <- (mono_next_assoc _ (selectBase (storageRooted base)) _).
   destruct (locateField d field) eqn:L; cbn [next].
   1: { apply observation_project, observation_select; exact H. }
   all: apply observation_impossible; intros p P; destruct (evalPartial d owner run e base);
     cbn in P; try discriminate; destruct (selectBase (storageRooted base) p0); discriminate.
 - eapply observation_bind; [exact H|]; intro vs; apply observation_refl.
 - observed_demand H; observed_common; apply observation_refl.
 - eapply observation_bind; [exact H|]; intro vs; apply observation_refl.
 - apply success_equal.
 - repeat rewrite mono_next_assoc;
   match goal with |- SuccessLe _ (next ?rr (fun p => next (demand p) ?kk))
     (next ?ss (fun q => next (demand q) ?ll)) =>
     rewrite <- (mono_next_assoc rr demand kk), <- (mono_next_assoc ss demand ll) end;
   eapply success_bind; [apply observation_demand; exact H|].
   intros a b EQ; subst b; eapply success_bind; [exact H0|]; intros vs ws EQ; subst ws; apply success_equal.
 - repeat rewrite mono_next_assoc;
   match goal with |- SuccessLe _ (next ?rr (fun p => next (demand p) ?kk))
     (next ?ss (fun q => next (demand q) ?ll)) =>
     rewrite <- (mono_next_assoc rr demand kk), <- (mono_next_assoc ss demand ll) end;
   eapply success_bind; [apply observation_demand; exact H|].
   intros a b EQ; subst b; apply success_equal.
 - apply success_equal.
 - repeat rewrite mono_next_assoc;
   match goal with |- SuccessLe _ (next ?rr (fun p => next (demand p) ?kk))
     (next ?ss (fun q => next (demand q) ?ll)) =>
     rewrite <- (mono_next_assoc rr demand kk), <- (mono_next_assoc ss demand ll) end;
   eapply success_bind; [apply observation_demand; exact H|].
   intros a b EQ; subst b; apply success_equal.
 - repeat rewrite mono_next_assoc;
   match goal with |- SuccessLe _ (next ?rr (fun p => next (demand p) ?kk))
     (next ?ss (fun q => next (demand q) ?ll)) =>
     rewrite <- (mono_next_assoc rr demand kk), <- (mono_next_assoc ss demand ll) end;
   eapply success_bind; [apply observation_demand; exact H|].
   intros a b EQ; subst b; apply success_equal.
Qed.
End Expressions.

Print Assumptions observed_expression.
