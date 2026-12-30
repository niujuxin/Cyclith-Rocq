Require Export Cyclith.Activation.Masked.MonoControl.
Import ListNotations.
Inductive ProjectionStep := ObserveChecked (l : Layout) | ObserveProject (u : Region).
Definition projectionStep s (p : PartialValue) : Result PartialValue := match s with
 | ObserveChecked l => take v <- checked l (partialPayload p); Done (mkPartialValue v (knownMask p))
 | ObserveProject u => partialProject p u end.
Fixpoint projectionReplay (ss : list ProjectionStep) (r : Result PartialValue) : Result Value :=
 match ss with [] => take p <- r; demand p
 | s::tail => projectionReplay tail (take p <- r; projectionStep s p) end.
Definition ObservationLe (r s : Result PartialValue) :=
 forall ss, SuccessLe eq (projectionReplay ss r) (projectionReplay ss s).
Lemma observation_refl r : ObservationLe r r.
Proof. intro ss; apply success_equal. Qed.
Lemma observation_trans r s t : ObservationLe r s -> ObservationLe s t -> ObservationLe r t.
Proof.
 intros H K ss x X; destruct (H ss x X) as [y [Y ->]]; exact (K ss y Y).
Qed.
Lemma projectionReplay_failure ss r :
 (forall p, r <> Done p) -> forall v, projectionReplay ss r <> Done v.
Proof.
 revert r; induction ss; intros r H v; destruct r; cbn in *; try discriminate;
 try (exfalso; apply (H p); reflexivity).
 all: apply IHss; intros p P; discriminate.
Qed.
Lemma observation_bind {A} (a b : Result A) (k l : A -> Result PartialValue) :
 SuccessLe eq a b -> (forall v, ObservationLe (k v) (l v)) ->
 ObservationLe (next a k) (next b l).
Proof.
 intros H K ss x X; destruct a as [v| | | |].
 - destruct (H _ eq_refl) as [y [Y EQ]]; subst y; rewrite Y; cbn in *; apply K; exact X.
 - exact (False_rect _ (projectionReplay_failure ss Missing ltac:(intros p P; discriminate) x X)).
 - exact (False_rect _ (projectionReplay_failure ss Invalid ltac:(intros p P; discriminate) x X)).
 - exact (False_rect _ (projectionReplay_failure ss Unsafe ltac:(intros p P; discriminate) x X)).
 - exact (False_rect _ (projectionReplay_failure ss Exhausted ltac:(intros p P; discriminate) x X)).
Qed.
Lemma observation_next step r s : ObservationLe r s ->
 ObservationLe (next r (projectionStep step)) (next s (projectionStep step)).
Proof. intros H ss; exact (H (step::ss)). Qed.
Lemma observation_demand r s : ObservationLe r s -> SuccessLe eq (next r demand) (next s demand).
Proof. intro H; exact (H []). Qed.
Lemma observation_select rooted r s : ObservationLe r s ->
 ObservationLe (next r (selectBase rooted)) (next s (selectBase rooted)).
Proof.
 intro H; destruct rooted; cbn [selectBase].
 - destruct r,s; cbn in *; exact H.
 - unfold selectBase; rewrite <- !mono_next_assoc; apply observation_bind; [apply observation_demand; exact H|].
   intro v; apply observation_refl.
Qed.
Lemma observation_checked l r s : ObservationLe r s -> ObservationLe
 (take p <- r; take v <- checked l (partialPayload p); Done (mkPartialValue v (knownMask p)))
 (take p <- s; take v <- checked l (partialPayload p); Done (mkPartialValue v (knownMask p))).
Proof. apply (observation_next (ObserveChecked l)). Qed.
Lemma observation_project u r s : ObservationLe r s ->
 ObservationLe (next r (fun p => partialProject p u)) (next s (fun p => partialProject p u)).
Proof. apply (observation_next (ObserveProject u)). Qed.
Inductive StorageStep :=
 | ReplayStore (a : Address) (v : Value)
 | ReplayBind (k : Slot) (v : Value)
 | ReplayForget (i : SymbolId)
 | ReplayFresh.
Definition storageStep d s e := match s with
 | ReplayStore a v => store d e a v
 | ReplayBind k v => Done (bindFull e k v)
 | ReplayForget i => Done (forgetPartial e i)
 | ReplayFresh => Done (freshPartial e) end.
Fixpoint storageReplay d ss e : Result PartialEnv := match ss with
 | [] => Done e
 | s::tail => take mid <- storageStep d s e; storageReplay d tail mid end.
Definition StorageObservationLe e f := forall k,
 ObservationLe (fetch (partialLookup e k)) (fetch (partialLookup f k)).
Definition ContextualStorageLe d e f := forall ss,
 SuccessLe StorageObservationLe (storageReplay d ss e) (storageReplay d ss f).
Lemma storageObservation_refl e : StorageObservationLe e e.
Proof. intro k; apply observation_refl. Qed.
Lemma storageObservation_trans e f g : StorageObservationLe e f ->
 StorageObservationLe f g -> StorageObservationLe e g.
Proof. intros H K k; eapply observation_trans; [apply H|apply K]. Qed.
Theorem contextualStorage_refl d e : ContextualStorageLe d e e.
Proof. intros ss x X; exists x; split; [exact X|apply storageObservation_refl]. Qed.
Theorem contextualStorage_trans d e f g : ContextualStorageLe d e f ->
 ContextualStorageLe d f g -> ContextualStorageLe d e g.
Proof.
 intros H K ss x X; destruct (H ss x X) as [y [Y R]].
 destruct (K ss y Y) as [z [Z S]]; exists z; split; [exact Z|].
 eapply storageObservation_trans; eauto.
Qed.
Lemma contextualStorage_observe d e f : ContextualStorageLe d e f -> StorageObservationLe e f.
Proof.
 intro H; destruct (H [] e eq_refl) as [y [Y O]]; inversion Y; subst; exact O.
Qed.
Theorem contextualStorage_step d e f s : ContextualStorageLe d e f ->
 SuccessLe (ContextualStorageLe d) (storageStep d s e) (storageStep d s f).
Proof.
 intros H mid M.
 destruct (H [s] mid ltac:(cbn [storageReplay]; rewrite M; reflexivity)) as [after [A O]].
 cbn [storageReplay] in A; destruct (storageStep d s f) eqn:F; cbn in A; try discriminate.
 inversion A; subst p; exists after; split; [reflexivity|].
 intros ss x X;
 destruct (H (s::ss) x ltac:(cbn [storageReplay]; rewrite M; exact X)) as [y [Y Q]].
 exists y; split; [cbn [storageReplay] in Y; rewrite F in Y; exact Y|exact Q].
Qed.
Print Assumptions contextualStorage_trans.
Print Assumptions contextualStorage_step.
Lemma contextualStorage_bind d e f k v : ContextualStorageLe d e f ->
 ContextualStorageLe d (bindFull e k v) (bindFull f k v).
Proof.
 intro H; destruct (contextualStorage_step d e f (ReplayBind k v) H _ eq_refl)
 as [after [A O]]; inversion A; subst; exact O.
Qed.
Lemma contextualStorage_forget d e f i : ContextualStorageLe d e f ->
 ContextualStorageLe d (forgetPartial e i) (forgetPartial f i).
Proof.
 intro H; destruct (contextualStorage_step d e f (ReplayForget i) H _ eq_refl)
 as [after [A O]]; inversion A; subst; exact O.
Qed.
Lemma contextualStorage_fresh d e f : ContextualStorageLe d e f ->
 ContextualStorageLe d (freshPartial e) (freshPartial f).
Proof.
 intro H; destruct (contextualStorage_step d e f ReplayFresh H _ eq_refl)
 as [after [A O]]; inversion A; subst; exact O.
Qed.
Print Assumptions contextualStorage_bind.
Lemma observation_impossible r s : (forall p, r <> Done p) -> ObservationLe r s.
Proof.
 intros H ss v V; exfalso; eapply projectionReplay_failure; [exact H|exact V].
Qed.
Lemma observation_interleave {A} r s (a b : Result A)
 (k : A -> PartialValue -> Result PartialValue) :
 SuccessLe eq a b ->
 (forall x, ObservationLe (next r (k x)) (next s (k x))) ->
 ObservationLe (take p <- r; take x <- a; k x p)
 (take p <- s; take x <- b; k x p).
Proof.
 intros H K; destruct a.
 1: { destruct (H _ eq_refl) as [y [Y EQ]]; subst y; rewrite Y.
   change (ObservationLe (next r (k a)) (next s (k a))); apply K. }
 all: apply observation_impossible; intros p P; destruct r; discriminate.
Qed.
Print Assumptions contextualStorage_refl.
Print Assumptions contextualStorage_observe.
Print Assumptions contextualStorage_forget.
Print Assumptions contextualStorage_fresh.
