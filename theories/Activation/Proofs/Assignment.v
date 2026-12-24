Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap Cyclith.Activation.Exec.Conversion Cyclith.Activation.Exec.Operands Cyclith.Activation.Exec.Eval Cyclith.Activation.Exec.Address Cyclith.Activation.Exec.Deposit Cyclith.Activation.Exec.Assignment.
Require Import Cyclith.Activation.Spec.Storage Cyclith.Activation.Spec.Operators Cyclith.Activation.Spec.Eval Cyclith.Activation.Spec.Address Cyclith.Activation.Spec.Deposit Cyclith.Activation.Spec.Assignment Cyclith.Activation.Spec.Claims.
Require Import Cyclith.Activation.Proofs.BitLaws Cyclith.Activation.Proofs.Operands Cyclith.Activation.Proofs.Eval Cyclith.Activation.Proofs.Address Cyclith.Activation.Proofs.Deposit.
Local Open Scope Z_scope.

Section Observation.
Context (d : TypedDesign) (owner : InstanceId) (run : Runner) (env : Env).
Local Abbreviation eval := (runExpr d owner run env).
Lemma captured_read ann old x :
  runCaptured d (eval old) x = eval (capturedView ann old x).
Proof.
  induction x as [ty|cv inner IH]; [reflexivity|].
  cbn [runCaptured]. rewrite IH. reflexivity.
Qed.
Lemma input_type ann old x : capturedType x = exprType old ->
  inputType x = exprType (capturedView ann old x).
Proof. destruct x; [exact (fun H => H)|reflexivity]. Qed.
Lemma compound_read ann old ctx :
  CompoundOp (fst (operation ctx)) -> snd (operation ctx) = exprType old ->
  runCompound d owner run env (eval old) ctx = eval (compoundView ann old ctx).
Proof.
  induction ctx as [a op x y|cv inner IH]; intros O T.
  - cbn [operation fst snd] in O,T. cbn [runCompound compoundView runExpr].
    fold (runExpr d owner run env). rewrite (captured_read ann), (input_type ann old x T).
    destruct op; try reflexivity; unfold CompoundOp in O; simpl in O; intuition discriminate.
  - cbn [runCompound]. rewrite (IH O T). reflexivity.
Qed.
End Observation.

Theorem rhs_observation : RhsObservation.
Proof.
  unfold RhsObservation, RhsForm, rhsView. intros d owner run env a addr F H.
  destruct (assignment_rhs a) as [x|ctx]; [reflexivity|]. destruct F as [_ [O T]].
  cbn [runRhs]. rewrite (target_observation _ _ _ _ _ _ H). now apply compound_read.
Qed.
Theorem update_exact : UpdateExact.
Proof.
  unfold UpdateExact,runUpdate. intros env addr op v. rewrite packed_next.
  apply ex_iff_morphism. intro x. rewrite done_eq. split.
  - intros [E ->]. eexists. split; [exact E|]. split; [|reflexivity].
    split; [reflexivity|]. unfold raw, atInput, number. cbn [szValue].
    rewrite bits.unsigned_of_Z. destruct op; reflexivity.
  - intros [y [E [[W U] ->]]]. split; [exact E|]. f_equal. apply sz_ext; [exact W|].
    unfold atInput,number. cbn [szValue]. rewrite bits.unsigned_of_Z. destruct op; exact U.
Qed.

Lemma pair_done {A B} (r : Result A) (k : A -> Result B) a b :
  (take x <- r; take y <- k x; Done (x,y)) = Done (a,b) <-> r = Done a /\ k a = Done b.
Proof.
  rewrite next_done. split.
  - intros [x [X E]]. apply next_done in E. destruct E as [y [Y [= -> ->]]]. auto.
  - intros [X Y]. exists a. split; [exact X|now rewrite Y].
Qed.
Lemma assign_pair d owner run env a addr v :
  captureWrite d owner run env (SAssign a) = Done (addr,v) <->
  resolveTarget d owner run env (assignment_target a) = Done addr /\
  runRhs d owner run env addr (assignment_rhs a) = Done v.
Proof.
  exact (pair_done (resolveTarget d owner run env (assignment_target a))
    (fun b => runRhs d owner run env b (assignment_rhs a)) addr v).
Qed.
Lemma update_pair d owner run env ann target op form cv addr v :
  captureWrite d owner run env (SIncDec ann target op form cv) = Done (addr,v) <->
  resolveTarget d owner run env target = Done addr /\ runUpdate env addr op = Done v.
Proof.
  exact (pair_done (resolveTarget d owner run env target) (fun b => runUpdate env b op) addr v).
Qed.
Lemma capture_form d owner (R : Body) (run : Runner) env stmt addr v :
  (forall f e out, run f e = Done out <-> R f e out) ->
  (match stmt with SAssign a => RhsForm a | _ => True end) ->
  (captureWrite d owner run env stmt = Done (addr,v) <-> Captures d owner R env stmt addr v).
Proof.
  intros H W.
  destruct stmt as [| | |a|ann target op form cv| | | | | |];
    cbn [Captures]; try solve [split; [discriminate|contradiction]].
  - unfold Assigns.
    rewrite assign_pair, <- (target_exact _ _ _ _ _ _ _ H), <- (expression_exact _ _ _ _ _ _ _ H).
    split; intros [A B]; split; try assumption.
    + now rewrite (rhs_observation _ _ _ _ _ _ W A) in B.
    + now rewrite (rhs_observation _ _ _ _ _ _ W A).
  - unfold Updates. rewrite update_pair, <- (target_exact _ _ _ _ _ _ _ H), (update_exact _ _ _ _).
    split; intros [A [x [y [B C]]]]; split; try assumption; exists x,y; split; try assumption.
    + now rewrite (target_observation _ _ _ _ _ _ A), (expression_exact _ _ _ _ _ _ _ H) in B.
    + now rewrite (target_observation _ _ _ _ _ _ A), (expression_exact _ _ _ _ _ _ _ H).
Qed.
Theorem capture_exact : CaptureExact.
Proof.
  unfold CaptureExact. intros d owner R run env o k stmt addr v H W.
  apply capture_form; [exact H|]. destruct stmt; try exact I. exact (proj1 W).
Qed.
Lemma target_shape d owner run env o target l addr :
  UniqueKeys (type_table d) -> WFTarget d o target l ->
  resolveTarget d owner run env target = Done addr -> addressLayout addr = l.
Proof.
  intros U [_ W] E. apply resolved_shape in E. unfold targetType,shapeOf in E.
  apply layoutOf_sound in E. assert (T : AtLayout d (exprType (targetView target)) l) by
    (destruct (targetView target); exact (proj1 W)).
  destruct T as [h L]. now rewrite (unique_layout _ _ _ _ _ _ U L E).
Qed.
Theorem capture_layout : CaptureLayout.
Proof.
  unfold CaptureLayout. intros d owner run env o k stmt addr v U W E.
  destruct stmt as [| | |a|ann target op form cv| | | | | |]; try discriminate.
  1: apply assign_pair in E.
  2: apply update_pair in E.
  all: destruct E as [A B].
  - cbn [WFStmt] in W. destruct W as [F [_ [l [T X]]]]. rewrite (target_shape _ _ _ _ _ _ _ _ U T A).
    rewrite (rhs_observation _ _ _ _ _ _ F A) in B. eapply typed_result; eauto.
  - apply update_exact in B. destruct B as [x [y [X [[Y _] ->]]]].
    apply address_fits in X. destruct (addressLayout addr);
      cbn [ValueFits] in X |- *; [congruence|contradiction].
Qed.
Theorem capture_effect : CaptureEffect.
Proof.
  unfold CaptureEffect. intros d owner R run env o k stmt addr v after H W C S.
  split; [exact (proj1 (capture_exact d owner R run env o k stmt addr v H W) C)|].
  exact (store_effect _ _ _ _ S).
Qed.
