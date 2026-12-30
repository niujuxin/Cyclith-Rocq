Require Export Cyclith.Activation.Masked.Statement.
Require Export Cyclith.Activation.Masked.HeightLaws.
Require Import Cyclith.Activation.Proofs.Operands.
Require Import Cyclith.Activation.Proofs.RegionLaws.

Definition capturePartialOutput d parent run env binding childValue : Result (option (Address * Value)) :=
  match binding with
  | OutputValue target ctx =>
      take a <- resolvePartialTarget d parent run env target;
      take v <- runOutput d childValue ctx; Done (Some (a,v))
  | OpenOutput _ => Done None
  | _ => Invalid end.

(* One complete-value driver. Combining drivers is a separate operation. *)
Definition storePartialOutput d env (write : option (Address * Value)) := match write with
  | Some (a,v) => store d env a v | None => Done env end.

Lemma flatHeight_captureOutput d parent r t e binding childValue :
  (forall f env, Refines (r f env) (t f env)) ->
  Refines (capturePartialOutput d parent r e binding childValue)
    (capturePartialOutput d parent t e binding childValue).
Proof.
  intro H. destruct binding; cbn [capturePartialOutput]; try apply refines_refl.
  apply refines_next; [apply flatHeight_target; exact H|intro; apply refines_refl].
Qed.

Theorem capturePartialOutput_height d parent n m e binding childValue : (n <= m)%nat ->
  Refines
    (capturePartialOutput d parent (statementBody (runStmtPartial d parent n)) e binding childValue)
    (capturePartialOutput d parent (statementBody (runStmtPartial d parent m)) e binding childValue).
Proof.
  intro L. apply flatHeight_captureOutput. now apply flatHeight_runner.
Qed.

Lemma atType_fits d ty r v :
  atType d ty r = Done v ->
  exists l, shapeOf d ty = Some l /\ ValueFits l v.
Proof.
  unfold atType. rewrite next_done. intros [l [L H]]. apply require_done in L.
  apply next_done in H. destruct H as [u [_ C]]. apply checked_done in C.
  destruct C as [<- F]. exists l. auto.
Qed.

Lemma castResult_fits d cv r v :
  castResult d cv r = Done v ->
  exists l, shapeOf d (conversion_to cv) = Some l /\ ValueFits l v.
Proof.
  unfold castResult. apply atType_fits.
Qed.

Lemma runOutput_fits d childValue ctx v :
  runOutput d childValue ctx = Done v ->
  exists l, shapeOf d (outputType ctx) = Some l /\ ValueFits l v.
Proof.
  destruct ctx; cbn [runOutput outputType].
  - apply atType_fits.
  - apply castResult_fits.
Qed.

Lemma resolvedPartial_shape d owner run env x a :
  resolvePartialTarget d owner run env x = Done a ->
  shapeOf d (targetType x) = Some (addressLayout a).
Proof.
  destruct x; cbn [resolvePartialTarget]; rewrite next_done; intros [shape [L E]];
    apply require_done in L; repeat (rewrite next_done in E; destruct E as [? [? E]]);
    injection E as <-; exact L.
Qed.

Theorem capturePartialOutput_layout d parent run env port binding childValue a v :
  UniqueKeys (type_table d) -> BindingOK d parent port binding ->
  capturePartialOutput d parent run env binding childValue = Done (Some (a,v)) ->
  ValueFits (addressLayout a) v.
Proof.
  intros U B E. destruct binding as [| |target ctx| |]; try discriminate.
  unfold BindingOK in B. destruct (port_direction port); [contradiction|].
  destruct B as [_ [_ [[h [k [l [L M]]]] _]]]. cbn [capturePartialOutput] in E.
  apply next_done in E. destruct E as [addr [A E]]. apply next_done in E.
  destruct E as [y [Y [= -> ->]]]. apply resolvedPartial_shape in A. apply layoutOf_sound in A.
  destruct (runOutput_fits _ _ _ _ Y) as [t [T F]]. apply layoutOf_sound in T.
  unfold targetType in A. rewrite <- (unique_layout _ _ _ _ _ _ U L A), (unique_layout _ _ _ _ _ _ U M T).
  exact F.
Qed.
