Require Export Cyclith.Activation.Masked.Laws.
Import ListNotations.
Definition SuccessLe {A B} (R : A -> B -> Prop) (a : Result A) (b : Result B) :=
 forall x, a = Done x -> exists y, b = Done y /\ R x y.
Lemma success_bind {A B C D} (R : A -> B -> Prop) (S : C -> D -> Prop)
 (a : Result A) (b : Result B) (f : A -> Result C) (g : B -> Result D) :
 SuccessLe R a b -> (forall x y, R x y -> SuccessLe S (f x) (g y)) ->
 SuccessLe S (next a f) (next b g).
Proof.
 intros H K z Z; destruct a; cbn in Z; try discriminate.
 destruct (H _ eq_refl) as [y [Y Rxy]]. rewrite Y; cbn; exact (K _ _ Rxy _ Z).
Qed.
Lemma success_equal {A} (r : Result A) : SuccessLe eq r r.
Proof. intros x H; exists x; auto. Qed.
Section Flow.
Context (E : PartialEnv -> PartialEnv -> Prop).
Definition MonoExit a b := match a,b with
 | PReturned x,PReturned y => x = y
 | PFellThrough e,PFellThrough f => E e f | _,_ => False end.
Definition MonoOutput (a b : PartialExit * (Writes * Writes)) :=
 MonoExit (fst a) (fst b) /\ snd a = snd b.
Definition MonoCommand (a b : Command) := forall e f, E e f -> SuccessLe MonoOutput (a e) (b f).
Definition MonoProbe (a b : Probe) := forall j e f, E e f ->
 SuccessLe (fun x y => match x,y with
 | None,None => True | Some e,Some f => E e f | _,_ => False end) (a j e) (b j f).
Lemma skip_mono : MonoCommand skip skip.
Proof. intros e f H x X; inversion X; subst; eexists; split; [reflexivity|]; split; auto. Qed.
Lemma followedBy_mono a b c d : MonoCommand a c -> MonoCommand b d ->
 MonoCommand (followedBy a b) (followedBy c d).
Proof.
 intros A B e f H; unfold followedBy.
 eapply success_bind; [apply A; exact H|].
 intros [x ws] [y vs] [X W]; cbn in *; subst vs.
 destruct x,y; cbn in X; try contradiction.
 - subst; intros z Z; inversion Z; subst; eexists; split; [reflexivity|]; split; reflexivity.
 - eapply success_bind; [apply B; exact X|].
   intros [z ps] [t qs] [Z V]; cbn in *; subst qs.
   intros out O; inversion O; subst; eexists; split; [reflexivity|]; split; [exact Z|reflexivity].
Qed.
Lemma runSeq_mono a b xs : (forall s, MonoCommand (a s) (b s)) ->
 MonoCommand (runSeq a xs) (runSeq b xs).
Proof. intro H; induction xs; cbn; [apply skip_mono|apply followedBy_mono; auto]. Qed.
Lemma iterate_mono a b c d n j : MonoProbe a c -> MonoCommand b d ->
 MonoCommand (iterate a b n j) (iterate c d n j).
Proof.
 intros A B; revert j; induction n; intros j e f H; cbn.
 - eapply success_bind; [apply A; exact H|].
   intros x y X; destruct x,y; cbn in X; try contradiction.
   + intros z Z; discriminate.
   + apply skip_mono; exact H.
 - eapply success_bind; [apply A; exact H|].
   intros x y X; destruct x,y; cbn in X; try contradiction.
   + apply followedBy_mono; [exact B|apply IHn|exact X].
   + apply skip_mono; exact H.
Qed.
Lemma repeatTest_mono count : MonoProbe (repeatTest count) (repeatTest count).
Proof.
 intros j e f H x X; unfold repeatTest in *.
 destruct (N.ltb j count); inversion X; subst; eexists; split; try reflexivity; assumption || exact I.
Qed.
Section Primitives.
Context (design : TypedDesign) (owner : InstanceId) (run : Runner).
Record MonoPrimitives : Prop := {
 mono_expression : forall e f x, E e f -> SuccessLe eq
 (evalDemand design owner run e x) (evalDemand design owner run f x);
 mono_declaration : forall e f i init, E e f -> SuccessLe E
 (declareLocal design owner run e i init) (declareLocal design owner run f i init);
 mono_write : forall s kind, MonoCommand
 (fun e => issueWrite design owner run e s kind) (fun f => issueWrite design owner run f s kind);
 mono_choice : forall e f sel q cs fallback found, E e f -> SuccessLe eq
 (choosePartial design owner run e sel q cs fallback found)
 (choosePartial design owner run f sel q cs fallback found);
 mono_foreach : forall dims, MonoProbe (eachTest design dims) (eachTest design dims)
}.
Context (primitives : MonoPrimitives).
Lemma forTest_mono stop : MonoProbe (forTest design owner run stop) (forTest design owner run stop).
Proof.
 intros j e f H; unfold forTest; destruct stop as [x|].
 - eapply success_bind; [apply (mono_expression primitives); exact H|].
   intros v w ->; destruct (packedValue w); cbn; try (intros z Z; discriminate).
   destruct (nonzero s); intros z Z; inversion Z; subst; eexists; split; try reflexivity; assumption || exact I.
 - intros z Z; inversion Z; subst; eexists; split; [reflexivity|exact H].
Qed.
Context (ps ns : Executor).
Context (substatements : forall s, MonoCommand (ps s) (ns s)).
Lemma branch_mono sel q cs : MonoCommand
 (branch design owner run ps sel q cs) (branch design owner run ns sel q cs).
Proof.
 intros e f H; unfold branch.
 eapply success_bind; [apply (mono_choice primitives); exact H|].
 intros x y ->; destruct y; [apply substatements|apply skip_mono]; exact H.
Qed.
Theorem execute_mono n s : MonoCommand
 (execute design owner run ps n s) (execute design owner run ns n s).
Proof.
 destruct s; unfold execute.
 - apply skip_mono.
 - apply runSeq_mono; exact substatements.
 - intros e f H; eapply success_bind; [apply (mono_declaration primitives); exact H|].
   intros x y X; apply skip_mono; exact X.
 - destruct (rhsFormb assignment); [apply (mono_write primitives)|].
   intros e f H z Z; discriminate.
 - apply (mono_write primitives).
 - apply branch_mono.
 - intros e f H; eapply success_bind; [apply (mono_expression primitives); exact H|].
   intros v w ->; destruct (packedValue w); cbn; try (intros z Z; discriminate).
   apply branch_mono; exact H.
 - apply followedBy_mono; [apply runSeq_mono; exact substatements|].
   apply iterate_mono; [apply forTest_mono|].
   apply followedBy_mono; [apply substatements|apply runSeq_mono; exact substatements].
 - apply iterate_mono; [apply (mono_foreach primitives)|apply substatements].
 - intros e f H; eapply success_bind; [apply (mono_expression primitives); exact H|].
   intros v w ->; destruct (asIndex design (exprType count) w); cbn; try (intros z Z; discriminate).
   apply iterate_mono; [apply repeatTest_mono|apply substatements|exact H].
 - destruct value as [x|].
   + intros e f H; eapply success_bind; [apply (mono_expression primitives); exact H|].
     intros v w ->; intros z Z; inversion Z; subst; eexists; split; [reflexivity|]; split; reflexivity.
   + intros e f H z Z; discriminate.
Qed.
End Primitives.
End Flow.
Theorem runStmt_success_mono E design owner :
 (forall n, MonoPrimitives E design owner (statementBody (runStmtPartial design owner n))) ->
 forall height s, MonoCommand E (runStmtPartial design owner height s) (runStmtPartial design owner height s).
Proof.
 intros P height; induction height; intro s; cbn.
 - intros e f H z Z; discriminate.
 - apply execute_mono; [apply P|exact IHheight].
Qed.
Theorem activate_success_mono E design height proc :
 (forall e f, E e f -> E (freshPartial e) (freshPartial f)) ->
 (forall n, MonoPrimitives E design (process_owner proc)
 (statementBody (runStmtPartial design (process_owner proc) n))) ->
 forall e f, E e f -> SuccessLe
 (fun a b => E (fst (fst a)) (fst (fst b)) /\ snd (fst a) = snd (fst b) /\ snd a = snd b)
 (activate design height proc e) (activate design height proc f).
Proof.
 intros F P e f H; unfold activate.
 eapply success_bind; [apply (runStmt_success_mono E design (process_owner proc) P); now apply F|].
 intros [x [bs ns]] [y [cs ps]] [X W]; cbn in *; inversion W; subst.
 destruct x,y; cbn in X; try contradiction.
 - intros z Z; discriminate.
 - intros z Z; inversion Z; subst; eexists; split; [reflexivity|]; cbn; auto.
Qed.
Print Assumptions runStmt_success_mono.
Print Assumptions activate_success_mono.

(* The lane-order specialization exposes the primitive obligations explicitly. *)
Corollary activate_information_success design height proc :
 (forall e f, InformationLe e f ->
   InformationLe (freshPartial e) (freshPartial f)) ->
 (forall n, MonoPrimitives InformationLe design (process_owner proc)
   (statementBody (runStmtPartial design (process_owner proc) n))) ->
 forall e f after bs ns, InformationLe e f ->
 activate design height proc e = Done (after,bs,ns) ->
 exists after', activate design height proc f = Done (after',bs,ns) /\
   InformationLe after after'.
Proof.
 intros F P e f after bs ns H A.
 destruct (activate_success_mono InformationLe design height proc F P e f H _ A)
 as [[[after' bs'] ns'] [B [L [W V]]]]. cbn in W,V,L; subst.
 exists after'; auto.
Qed.
Print Assumptions activate_information_success.
