From Stdlib Require Import Lia.
Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap Cyclith.Activation.Exec.Conversion Cyclith.Activation.Exec.Operands Cyclith.Activation.Exec.Operators Cyclith.Activation.Exec.Eval.
Require Import Cyclith.Activation.Spec.Storage Cyclith.Activation.Spec.Bits Cyclith.Activation.Spec.Rules Cyclith.Activation.Spec.Operands Cyclith.Activation.Spec.Operators Cyclith.Activation.Spec.Eval Cyclith.Activation.Spec.Claims.
Require Import Cyclith.Activation.Proofs.Bindings Cyclith.Activation.Proofs.Operands Cyclith.Activation.Proofs.Operators.
Import ListNotations.

Lemma finish_exact f out v : finishCall f out = Done v <-> Yields f out v.
Proof. destruct out; [cbn [finishCall Yields]; split; congruence|apply fetch_done]. Qed.
Theorem invocation_exact : InvocationExact.
Proof.
  unfold InvocationExact, invoke, Invoked. intros d R run fn vs v H. rewrite next_done.
  split.
  - intros [f [F T]]. apply require_done in F. destruct (function_lifetime f) eqn:L; [discriminate|].
    destruct (Nat.eqb_spec (List.length (formals f)) (List.length vs)); [|discriminate].
    apply next_done in T. destruct T as [out [E Y]]. apply H in E. apply finish_exact in Y.
    exists f,out. auto 7.
  - intros [f [out [F [L [A [E Y]]]]]]. exists f. rewrite require_done,L,(proj2 (Nat.eqb_eq _ _) A).
    split; [exact F|]. apply next_done. exists out. now rewrite H,finish_exact.
Qed.
Lemma cast_exact d cv x v :
  (take z <- require (runConversion d cv x); Done (VBits z)) = Done v <-> Cast d cv x v.
Proof.
  unfold Cast,runConversion. rewrite next_done. split.
  - intros [z [E [= <-]]]. apply require_done in E.
    destruct (packedAtb d (conversion_from cv)) as [p|] eqn:P; [|discriminate].
    destruct (packedAtb d (conversion_to cv)) as [q|] eqn:Q; [|discriminate].
    exists p,q,z. apply convert_exact in E. auto.
  - intros [p [q [z [P [Q [C ->]]]]]]. exists z. rewrite require_done,P,Q,(convert_exact _ _ _ _ _). auto.
Qed.
Lemma packed_next {A} r (k : SzBits -> Result A) v :
  (take a <- r; take b <- packedValue a; k b) = Done v <->
  exists b, r = Done (VBits b) /\ k b = Done v.
Proof.
  rewrite next_done. split.
  - intros [[x|xs] [E H]]; [exists x; split; assumption|discriminate].
  - intros [x [E H]]. exists (VBits x). split; assumption.
Qed.
Lemma boundary l r v : (take u <- r; checked l u) = Done v <-> ValueFits l v /\ r = Done v.
Proof.
  rewrite next_done. split.
  - intros [u [U E]]. apply checked_done in E. destruct E as [-> E]. auto.
  - intros [V U]. exists v. rewrite checked_done. auto.
Qed.
Lemma index_exact {A} d t r (k : Z -> A) w :
  (take a <- r; take i <- asIndex d t a; Done (k i)) = Done w <->
  exists a p, r = Done (VBits a) /\ packedAtb d t = Some p /\ w = k (integer p a).
Proof.
  rewrite next_done. split.
  - intros [[x|xs] [E H]]; [|discriminate].
    unfold asIndex in H. destruct (packedAtb d t) as [p|] eqn:P; [|discriminate].
    exists x,p. split; [exact E|]. split; [reflexivity|]. injection H as <-. reflexivity.
  - intros [x [p [E [P ->]]]]. exists (VBits x). unfold asIndex. rewrite P. split; [exact E|reflexivity].
Qed.

Theorem expression_exact : ExpressionExact.
Proof.
  unfold ExpressionExact. intros d owner R run env e v H. revert v.
  induction e as [a c|a i|a cv x X|a op x X|a op x X y Y|a c C x X y Y|
    a xs S|a n x X|a x X s S|a x X fi|a fn xs S|a op x X|a form pl xs S|
    |x X xs S|x X|r|x X n|x X n] using Expr_mut with
    (P0 := fun xs => forall vs, runArgs d owner run env xs = Done vs <-> ArgumentsEval d owner R env xs vs)
    (P1 := fun s => forall w, runWindow d owner run env s = Done w <-> WindowEval d owner R env s w);
    intro v; cbn [runExpr runArgs runWindow Eval ArgumentsEval WindowEval];
    fold (Eval d owner R env) (runExpr d owner run env).
  14,17: apply done_eq.
  14: { rewrite next_done. split.
    - intros [z [A E]]. apply X in A. apply next_done in E. destruct E as [vs [B V]].
      apply S in B. rewrite done_eq in V. exists z,vs. auto.
    - intros [z [vs [A [B E]]]]. exists z. rewrite X,next_done. split; [exact A|].
      exists vs. now rewrite S,done_eq. }
  14: rewrite (index_exact _ _ _ Single).
  15: rewrite (index_exact _ _ _ (fun i => upward i n)).
  16: rewrite (index_exact _ _ _ (fun i => downward i n)).
  14-16: apply ex_iff_morphism; intro z; apply ex_iff_morphism; intro p; now rewrite X.
  all: rewrite next_done; apply ex_iff_morphism; intro l; rewrite require_done,boundary; apply same_left; apply same_left.
  - apply constant_exact.
  - apply read_exact.
  - rewrite packed_next. apply ex_iff_morphism. intro z. now rewrite X,cast_exact.
  - rewrite packed_next. apply ex_iff_morphism. intro z. now rewrite X,done_eq.
  - rewrite packed_next. apply ex_iff_morphism. intro z. rewrite X. apply same_left.
    destruct (short op z); [apply done_eq|]. rewrite next_done. apply ex_iff_morphism. intro p.
    rewrite require_done, packed_next. split.
    + intros [P [b [B E]]]. apply Y in B. apply next_done in E. destruct E as [q [Q V]].
      apply safe_done in Q. rewrite done_eq in V. exists b,q. auto.
    + intros [b [q [P [B [Q V]]]]]. split; [exact P|]. exists b. rewrite Y,next_done.
      split; [exact B|]. exists q. now rewrite safe_done,done_eq.
  - rewrite packed_next. apply ex_iff_morphism. intro z. rewrite C. apply same_left.
    destruct (nonzero z); [apply X|apply Y].
  - rewrite next_done. apply ex_iff_morphism. intro vs. rewrite S,next_done. split.
    + intros [A [z [E V]]]. apply require_done in E. rewrite done_eq in V. eauto.
    + intros [z [A [E V]]]. split; [exact A|]. exists z. now rewrite require_done,done_eq.
  - rewrite next_done. apply ex_iff_morphism. intro u. rewrite X,next_done. split.
    + intros [A [z [E V]]]. apply require_done in E. rewrite done_eq in V. eauto.
    + intros [z [A [E V]]]. split; [exact A|]. exists z. now rewrite require_done,done_eq.
  - rewrite next_done. apply ex_iff_morphism. intro u. rewrite X,next_done. split.
    + intros [A [w [E V]]]. apply S in E. apply selection_exact in V. eauto.
    + intros [w [A [E V]]]. split; [exact A|]. exists w. now rewrite S,(selection_exact _ _ _ _ _).
  - rewrite packed_next. apply ex_iff_morphism. intro z. now rewrite X,(member_exact _ _ _ _).
  - rewrite next_done. apply ex_iff_morphism. intro vs. now rewrite S,(invocation_exact _ _ _ _ _ _ H).
  - rewrite packed_next. apply ex_iff_morphism. intro z. now rewrite X,done_eq.
  - rewrite next_done. apply ex_iff_morphism. intro vs. now rewrite S,require_done.
Qed.
Theorem expression_layout : ExpressionLayout.
Proof.
  unfold ExpressionLayout. intros d owner R env x v. destruct x; intros [l [S [F _]]]; eauto.
Qed.

Lemma agrees_app d owner e f xs ys :
  Agrees d owner e f (xs ++ ys) <-> Agrees d owner e f xs /\ Agrees d owner e f ys.
Proof.
  unfold Agrees. split.
  - intro H. split; intros; eapply H; eauto; apply in_or_app; auto.
  - intros [A B] i s a M. apply in_app_or in M. destruct M; [apply A|apply B]; assumption.
Qed.
Theorem expression_local : ExpressionLocal.
Proof.
  unfold ExpressionLocal. intros d owner run e f x.
  induction x as [a c|a i|a cv x X|a op x X|a op x X y Y|a c C x X y Y|
    a xs S|a n x X|a x X s S|a x X fi|a fn xs S|a op x X|a form pl xs S|
    |x X xs S|x X|r|x X n|x X n] using Expr_mut with
    (P0 := fun xs => Agrees d owner e f (argRefs None xs) -> runArgs d owner run e xs = runArgs d owner run f xs)
    (P1 := fun s => Agrees d owner e f (indexRefs None s) -> runWindow d owner run e s = runWindow d owner run f s);
    cbn [refs argRefs indexRefs runExpr runArgs runWindow];
    fold (runExpr d owner run e) (runExpr d owner run f)
      (runArgs d owner run e) (runArgs d owner run f)
      (runWindow d owner run e) (runWindow d owner run f)
      (refs None) (argRefs None) (indexRefs None); rewrite ?agrees_app;
    intro H; try reflexivity; try solve [rewrite (X H); reflexivity |rewrite (S H); reflexivity |
      destruct H as [L R]; rewrite (X L),(S R); reflexivity].
  - unfold runRead. destruct (table_lookup symbol_id_eq_dec i _) as [s|] eqn:T; [|reflexivity].
    cbn [require next]. destruct (static_value s); [reflexivity|].
    destruct (slotOf owner i s) as [k|] eqn:A; [|reflexivity]. cbn [require next].
    now rewrite (H i s k (or_introl eq_refl) T A).
  - destruct H as [L R]. now rewrite (X L),(Y R).
  - destruct H as [B [L R]]. now rewrite (C B),(X L),(Y R).
  - assert (A : Agrees d owner e f (argRefs None xs)).
    { intros i s k M. apply (H i s k). now right. }
    now rewrite (S A).
Qed.
Theorem expression_equiv : ExpressionEquiv.
Proof.
  unfold ExpressionEquiv. intros d owner run e f x H. apply expression_local.
  intros i s a _ _ _. apply H.
Qed.

Theorem expression_deterministic : ExpressionDeterministic.
Proof.
  unfold ExpressionDeterministic. intros d owner R run env x v w H V W.
  apply (expression_exact d owner R run env x v H) in V.
  apply (expression_exact d owner R run env x w H) in W. congruence.
Qed.

Lemma return_exact d owner n f e out :
  returnBody d owner n f e = Done out <-> ReturnTree d owner n f e out.
Proof.
  revert f e out. induction n as [|n IH]; intros f e out; cbn [returnBody ReturnTree].
  - split; [discriminate|contradiction].
  - split.
    + destruct (function_body f) as [| | | | | | | | | |ann [x|]]; try discriminate.
      rewrite next_done. intros [v [V E]]. exists ann,x,v. rewrite done_eq in E.
      apply (expression_exact d owner _ _ _ _ _ IH) in V. auto.
    + intros [ann [x [v [F [V ->]]]]]. rewrite F,next_done. exists v.
      rewrite (expression_exact d owner _ _ _ _ _ IH). auto.
Qed.
Lemma evaluate_exact d owner n env x v :
  evaluate d owner n env x = Done v <-> Eval d owner (ReturnTree d owner n) env x v.
Proof. apply expression_exact. apply return_exact. Qed.

Definition Refines {A} (a b : Result A) := a <> Exhausted -> a = b.
Lemma refines_refl {A} (a : Result A) : Refines a a.
Proof. now intros _. Qed.
Lemma refines_next {A B} a b (k h : A -> Result B) :
  Refines a b -> (forall x, Refines (k x) (h x)) -> Refines (next a k) (next b h).
Proof.
  unfold Refines. intros H K N. destruct a; try contradiction; rewrite <- H by discriminate;
    try reflexivity. now apply K.
Qed.
Lemma refines_invoke d (r t : Runner) fn vs :
  (forall f e, Refines (r f e) (t f e)) -> Refines (invoke d r fn vs) (invoke d t fn vs).
Proof.
  intro H. unfold invoke. apply refines_next; [apply refines_refl|]. intro f.
  destruct (function_lifetime f); [apply refines_refl|]. destruct (Nat.eqb _ _);
    [apply refines_next; [apply H|intro]|]; apply refines_refl.
Qed.
Lemma refines_expr d owner (r t : Runner) env x :
  (forall f e, Refines (r f e) (t f e)) ->
  Refines (runExpr d owner r env x) (runExpr d owner t env x).
Proof.
  intro H. induction x using Expr_mut with
    (P0 := fun xs => Refines (runArgs d owner r env xs) (runArgs d owner t env xs))
    (P1 := fun s => Refines (runWindow d owner r env s) (runWindow d owner t env s));
    cbn [runExpr runArgs runWindow].
  all: repeat first [assumption | apply refines_refl | apply refines_invoke; exact H |
    apply refines_next; [|intro] |
    match goal with
    | |- Refines (match short ?op ?a with _ => _ end) _ => destruct (short op a)
    | |- Refines (if nonzero ?a then _ else _) _ => destruct (nonzero a)
    end].
Qed.
Theorem depth_stable : DepthStable.
Proof.
  unfold DepthStable. intros d owner n m env x L. unfold evaluate. apply refines_expr.
  revert m L. induction n as [|n IH]; intros [|m] L f e; try lia;
    cbn [returnBody]; try solve [unfold Refines; contradiction].
  destruct (function_body f) as [| | | | | | | | | |ann [y|]]; try apply refines_refl.
  apply refines_next; [apply refines_expr; apply IH; lia|intro; apply refines_refl].
Qed.
Theorem finite_exact : FiniteExact.
Proof.
  unfold FiniteExact,FiniteEval. intros d owner env x v. split.
  - intros [n E]. apply evaluate_exact in E. exists n. intros m L.
    rewrite <- (depth_stable d owner n m env x L); congruence.
  - intros [n E]. exists n. apply evaluate_exact,E. lia.
Qed.
Theorem finite_deterministic : FiniteDeterministic.
Proof.
  unfold FiniteDeterministic. intros d owner env x v w V W.
  apply finite_exact in V. apply finite_exact in W. destruct V as [n A], W as [m B].
  specialize (A (n+m)%nat ltac:(lia)). specialize (B (n+m)%nat ltac:(lia)). congruence.
Qed.

(* Aliases and unpacked dimensions are the only cases whose result layout
   is not already in the row. No completeness of the WF checker is needed. *)
Lemma unique_layout d h k i l t : UniqueKeys (type_table d) ->
  HasLayout d h i l -> HasLayout d k i t -> l = t.
Proof.
  intros U. revert k i l t. induction h as [|h IH]; intros [|k] i l t; try contradiction.
  intros [e [E L]] [f [F T]]. apply (lookup_spec type_id_eq_dec _ _ _ U) in E.
  apply (lookup_spec type_id_eq_dec _ _ _ U) in F. rewrite E in F. injection F as <-.
  destruct (type_desc e) as [a|r j p|r j|def fs p|def j p ms|def j].
  1,2,4,5: repeat match goal with
    | H : exists _, _ |- _ => destruct H as [? H]
    | H : _ /\ _ |- _ => destruct H as [? H]
    end; congruence.
  - destruct L as [a [A ->]], T as [b [B ->]]. f_equal. eapply IH; eauto.
  - destruct L as [_ A], T as [_ B]. eapply IH; eauto.
Qed.
Theorem typed_result : TypedResult.
Proof.
  unfold TypedResult. intros d owner run env x v l U W E.
  apply (expression_exact d owner (fun f e out => run f e = Done out) run env x v
    ltac:(intros; reflexivity)) in E.
  apply expression_layout in E. destruct E as [t [T F]]. unfold shapeOf in T.
  apply layoutOf_sound in T. assert (A : AtLayout d (exprType x) l) by (destruct x; exact (proj1 W)).
  destruct A as [h L]. now rewrite (unique_layout _ _ _ _ _ _ U L T).
Qed.
Lemma flag_inj a b : VBits (flag a) = VBits (flag b) -> a = b.
Proof.
  intro E. apply (f_equal (fun v => match v with VBits x => raw x | _ => 0%Z end)) in E.
  destruct a,b; vm_compute in E; congruence.
Qed.
Theorem logical_demand : LogicalDemand.
Proof.
  unfold LogicalDemand. intros d owner R env a x y p q b Q W P.
  cbn [Eval]. fold (Eval d owner R env). change (exprType (EBinary a BLogicalAnd x y)) with (result_type a).
  rewrite Q. unfold LogicalAnd. split.
  - intros [l [_ [_ [u [X S]]]]]. cbn [short] in S. destruct (nonzero u) eqn:E.
    + destruct S as [k [v [z [_ [Y [B V]]]]]]. cbn [binary] in B. rewrite E in B.
      injection B as <-. apply flag_inj in V. right. split; [eauto|].
      exists v. split; [exact Y|symmetry; exact V].
    + apply flag_inj in S. left. split; eauto.
  - intro H. exists (Packed q). split; [reflexivity|]. split; [cbn [ValueFits]; symmetry; exact W|].
    destruct H as [[[u [X E]] ->]|[[u [X E]] [v [Y F]]]]; exists u; split; [exact X| |exact X|];
      cbn [short]; rewrite E; [reflexivity|].
    exists p,v,(flag b). split; [exact P|]. split; [exact Y|]. cbn [binary]. now rewrite E,F.
Qed.
