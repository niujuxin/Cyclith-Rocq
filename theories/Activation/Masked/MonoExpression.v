From Stdlib Require Import FMapPositive.
Require Export Cyclith.Activation.Masked.MonoLanes.
Import ListNotations.
Definition MaskLe (m n : N) := forall i, N.testbit m i = true -> N.testbit n i = true.
Definition ValueInformation (p q : PartialValue) :=
 partialPayload p = partialPayload q /\ MaskLe (knownMask p) (knownMask q).
(* A concrete, presence-preserving subrelation of shape-and-lane extension.
   Unknown payloads are held fixed, whereas masks may grow. *)
Definition StableInformation e f :=
 (forall k, lookup (partialData e) k = lookup (partialData f) k) /\
 (forall k, MaskLe (maskAt e k) (maskAt f k)).
Lemma maskLe_refl m : MaskLe m m.
Proof. intros i H; exact H. Qed.
Lemma valueInformation_refl p : ValueInformation p p.
Proof. split; [reflexivity|apply maskLe_refl]. Qed.
Lemma maskLe_land m n w : MaskLe m n -> MaskLe (N.land m w) (N.land n w).
Proof.
 intros H i; rewrite !N.land_spec; intros A; apply Bool.andb_true_iff in A.
 apply Bool.andb_true_iff; destruct A; split; auto.
Qed.
Lemma maskLe_shift m n off : MaskLe m n -> MaskLe (N.shiftr m off) (N.shiftr n off).
Proof. intros H i; rewrite !N.shiftr_spec'; apply H. Qed.
Lemma maskLe_coverage m n w : MaskLe m n -> N.land m w = w -> N.land n w = w.
Proof.
 intros H C; apply N.bits_inj; intro i; rewrite N.land_spec.
 pose proof (f_equal (fun x => N.testbit x i) C) as B.
 cbn beta in B; rewrite N.land_spec in B.
 destruct (N.testbit w i) eqn:W; [|apply Bool.andb_false_r].
 apply Bool.andb_true_iff in B; destruct B as [B _]; rewrite (H i B); reflexivity.
Qed.
Lemma demand_information p q : ValueInformation p q -> SuccessLe eq (demand p) (demand q).
Proof.
 destruct p as [v m], q as [w n]; intros [P M]; cbn in P,M; subst w.
 unfold demand, fullyKnown; cbn [partialPayload knownMask]; fold (fullMask v); destruct (N.eqb (N.land m (fullMask v)) (fullMask v)) eqn:C.
 - apply N.eqb_eq in C; rewrite (maskLe_coverage _ _ _ M C), N.eqb_refl; apply success_equal.
 - intros x X; discriminate.
Qed.
Lemma lookup_information e f k : StableInformation e f ->
 SuccessLe ValueInformation (fetch (partialLookup e k)) (fetch (partialLookup f k)).
Proof.
 intros [P M]; unfold partialLookup; rewrite <- (P k).
 destruct (lookup (partialData e) k); cbn.
 - intros x X; inversion X; subst; eexists; split; [reflexivity|]; split; [reflexivity|apply M].
 - intros x X; discriminate.
Qed.
Lemma stable_information_lanes e f : StableInformation e f -> InformationLe e f.
Proof.
 intros [P M] a i b H; unfold observePartial in *; rewrite <- (P (slot a)).
 destruct (lookup (partialData e) (slot a)); try discriminate.
 destruct (pathOffset (positions a) v); try discriminate.
 destruct (leafAt (positions a) v); try discriminate.
 destruct (_ && _) eqn:B; cbn in H |- *; try discriminate.
 destruct (N.testbit (maskAt e (slot a)) (n + Z.to_N i)) eqn:K; try discriminate.
 rewrite (M _ _ K), B; exact H.
 rewrite Bool.andb_false_r in B; discriminate.
Qed.
Lemma selectBase_information rooted p q : ValueInformation p q ->
 SuccessLe ValueInformation (selectBase rooted p) (selectBase rooted q).
Proof.
 intro H; destruct rooted; cbn [selectBase].
 - intros x X; inversion X; subst; eexists; split; [reflexivity|exact H].
 - eapply success_bind; [apply demand_information; exact H|].
   intros x y ->; intros z Z; inversion Z; subst; eexists; split; [reflexivity|apply valueInformation_refl].
Qed.
Lemma project_information p q u : ValueInformation p q ->
 SuccessLe ValueInformation (partialProject p u) (partialProject q u).
Proof.
 destruct p as [v m], q as [w n]; intros [P M]; cbn in P,M; subst w.
 unfold partialProject; cbn.
 destruct (project v u); cbn; try (intros x X; discriminate).
 intros x X; inversion X; subst; eexists; split; [reflexivity|].
 split; [reflexivity|apply maskLe_land, maskLe_shift; exact M].
Qed.
Lemma checked_information l p q : ValueInformation p q ->
 SuccessLe ValueInformation
 (take v <- checked l (partialPayload p); Done (mkPartialValue v (knownMask p)))
 (take v <- checked l (partialPayload q); Done (mkPartialValue v (knownMask q))).
Proof.
 destruct p as [v m], q as [w n]; intros [P M]; cbn in P,M; subst w.
 unfold checked; cbn; destruct (conforms l v); cbn; try (intros x X; discriminate).
 intros x X; inversion X; subst; eexists; split; [reflexivity|]; split; [reflexivity|exact M].
Qed.
Section Expressions.
Context (d : TypedDesign) (owner : InstanceId) (run : Runner) (e f : PartialEnv).
Context (extension : StableInformation e f).
Lemma full_result_information r : SuccessLe ValueInformation
 (take v <- r; Done (fullValue v)) (take v <- r; Done (fullValue v)).
Proof.
 destruct r; cbn; try (intros x X; discriminate).
 intros x X; inversion X; subst; eexists; split; [reflexivity|apply valueInformation_refl].
Qed.
Ltac same_result := intros z Z; exists z; split; [exact Z|apply valueInformation_refl].
Lemma mono_next_assoc {A B C} (r : Result A) (ff : A -> Result B) (gg : B -> Result C) :
 next (next r ff) gg = next r (fun x => next (ff x) gg).
Proof. destruct r; reflexivity. Qed.
Ltac demand_step H :=
 repeat rewrite mono_next_assoc;
 let p := fresh "pv" in let q := fresh "qv" in let PQ := fresh "PQ" in
 eapply success_bind; [exact H|]; intros p q PQ; cbn [next];
 eapply success_bind; [apply demand_information; exact PQ|];
 let v := fresh "val" in let w := fresh "wal" in let EQ := fresh "EQ" in
 intros v w EQ; subst w; cbn [next].
Ltac common_step :=
 repeat rewrite mono_next_assoc;
 match goal with
 | |- SuccessLe _ (next ?r _) (next ?r _) =>
   eapply success_bind; [apply success_equal|]; let aa := fresh "aa" in let bb := fresh "bb" in let EE := fresh "EE" in intros aa bb EE; subst bb; cbn [next]
 end.
Theorem expression_information :
 (forall x, SuccessLe ValueInformation (evalPartial d owner run e x) (evalPartial d owner run f x)) /\
 (forall xs, SuccessLe eq (runArgs d owner run e xs) (runArgs d owner run f xs)) /\
 (forall s, SuccessLe eq (runWindow d owner run e s) (runWindow d owner run f s)).
Proof.
 apply Expr_all_ind; intros; cbn [evalPartial runArgs runWindow];
 try match goal with |- context[require (shapeOf d ?t)] =>
 destruct (shapeOf d t) as [l|] eqn:SH; cbn [require next];
 [|intros z Z; discriminate];
 eapply (success_bind ValueInformation);
 [|intros p q PQ; apply checked_information; exact PQ] end.
 - common_step; intros z Z; inversion Z; subst; eexists; split; [reflexivity|apply valueInformation_refl].
 - destruct (table_lookup symbol_id_eq_dec symbol (symbol_table d)) as [s|]; cbn [require next];
   try (intros z Z; discriminate).
   destruct (static_value s); cbn [next].
   + common_step; intros z Z; inversion Z; subst; eexists; split; [reflexivity|apply valueInformation_refl].
   + destruct (slotOf owner symbol s) as [k|]; cbn [require next]; try (intros z Z; discriminate).
     apply lookup_information; exact extension.
 - demand_step H; common_step; common_step; intros z Z; inversion Z; subst; eexists; split; [reflexivity|apply valueInformation_refl].
 - demand_step H; common_step; intros z Z; inversion Z; subst; eexists; split; [reflexivity|apply valueInformation_refl].
 - demand_step H; common_step.
   destruct (short op aa); cbn [next].
   + intros z Z; inversion Z; subst; eexists; split; [reflexivity|apply valueInformation_refl].
   + common_step; demand_step H0; common_step; common_step;
     intros z Z; inversion Z; subst; eexists; split; [reflexivity|apply valueInformation_refl].
 - demand_step H; common_step; destruct (nonzero aa).
   + exact H0.
   + exact H1.
 - eapply success_bind; [exact H|]; intros vs ws EQ; subst ws.
   common_step; intros z Z; inversion Z; subst; eexists; split; [reflexivity|apply valueInformation_refl].
 - demand_step H; common_step; intros z Z; inversion Z; subst; eexists; split; [reflexivity|apply valueInformation_refl].
 - eapply success_bind; [exact H|]; intros p q PQ.
   eapply success_bind; [apply selectBase_information; exact PQ|]; intros pp qq PP.
   eapply success_bind; [exact H0|]; intros u v EQ; subst v.
   common_step.
   apply project_information; exact PP.
 - eapply success_bind; [exact H|]; intros p q PQ.
   eapply success_bind; [apply selectBase_information; exact PQ|]; intros pp qq PP.
   common_step.
   apply project_information; exact PP.
 - eapply success_bind; [exact H|]; intros vs ws EQ; subst ws.
   common_step; intros z Z; inversion Z; subst; eexists; split; [reflexivity|apply valueInformation_refl].
 - demand_step H; common_step; intros z Z; inversion Z; subst; eexists; split; [reflexivity|apply valueInformation_refl].
 - eapply success_bind; [exact H|]; intros vs ws EQ; subst ws.
   common_step; intros z Z; inversion Z; subst; eexists; split; [reflexivity|apply valueInformation_refl].
 - apply success_equal.
 - demand_step H; eapply success_bind; [exact H0|]; intros vs ws EQ; subst ws; apply success_equal.
 - demand_step H; common_step; apply success_equal.
 - apply success_equal.
 - demand_step H; common_step; apply success_equal.
 - demand_step H; common_step; apply success_equal.
Qed.
Corollary evalDemand_information x : SuccessLe eq
 (evalDemand d owner run e x) (evalDemand d owner run f x).
Proof.
 unfold evalDemand; eapply success_bind; [apply expression_information|].
 intros p q PQ; apply demand_information; exact PQ.
Qed.
End Expressions.
Print Assumptions demand_information.
Print Assumptions project_information.
Print Assumptions stable_information_lanes.
Print Assumptions expression_information.
Print Assumptions evalDemand_information.
Lemma stable_shape_presence e f : StableInformation e f -> ShapePresenceExtension e f.
Proof.
 intro H; split; [apply stable_information_lanes; exact H|].
 intros k v V; exists v; split; [rewrite <- (proj1 H k); exact V|reflexivity].
Qed.
Print Assumptions stable_shape_presence.
