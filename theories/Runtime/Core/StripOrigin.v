(* Erase diagnostic metadata only. The design and function runner are never
   transformed: calls still observe the original function table. *)
Require Export Cyclith.Activation.Exec.Statement.
Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.Eval Cyclith.Activation.Exec.Address Cyclith.Activation.Exec.Assignment Cyclith.Activation.Exec.Control Cyclith.Activation.Exec.Conversion Cyclith.Activation.Exec.Operands.
Require Import Cyclith.Activation.Spec.Address Cyclith.Activation.Spec.Control.
Import ListNotations.

Definition stripOrigin : Origin := NoSourceOrigin FrontendComputedTypeOrigin.
Definition stripAnn (_ : NodeAnn) : NodeAnn := Build_NodeAnn (OccId 0) stripOrigin.
Definition stripExprAnn (a : ExprAnn) := Build_ExprAnn (stripAnn (node_ann a)) (result_type a).
Definition stripConversion (c : Conversion) := Build_Conversion
  (conversion_from c) (conversion_to c) (conversion_kind c) stripOrigin.

Fixpoint stripExpr (x : Expr) : Expr := match x with
| EConstant a c => EConstant (stripExprAnn a) c
| ERead a i => ERead (stripExprAnn a) i
| EConvert a c x => EConvert (stripExprAnn a) (stripConversion c) (stripExpr x)
| EUnary a op x => EUnary (stripExprAnn a) op (stripExpr x)
| EBinary a op x y => EBinary (stripExprAnn a) op (stripExpr x) (stripExpr y)
| EConditional a c x y => EConditional (stripExprAnn a) (stripExpr c) (stripExpr x) (stripExpr y)
| EConcat a xs => EConcat (stripExprAnn a) (stripExprs xs)
| EReplicate a n x => EReplicate (stripExprAnn a) n (stripExpr x)
| ESelect a x s => ESelect (stripExprAnn a) (stripExpr x) (stripSelection s)
| EMember a x fi => EMember (stripExprAnn a) (stripExpr x) fi
| ECall a fn xs => ECall (stripExprAnn a) fn (stripExprs xs)
| EBuiltinValue a op x => EBuiltinValue (stripExprAnn a) op (stripExpr x)
| EAggregate a f p xs => EAggregate (stripExprAnn a) f p (stripExprs xs)
end
with stripExprs (xs : ExprSeq) : ExprSeq := match xs with
| ENil => ENil | ECons x xs => ECons (stripExpr x) (stripExprs xs) end
with stripSelection (s : Selection) : Selection := match s with
| ElementIndex x => ElementIndex (stripExpr x)
| FixedPart r => FixedPart r
| IndexedPartUp x n => IndexedPartUp (stripExpr x) n
| IndexedPartDown x n => IndexedPartDown (stripExpr x) n end.

Fixpoint stripTarget (x : LValue) : LValue := match x with
| LSymbol a i => LSymbol (stripExprAnn a) i
| LSelect a x s => LSelect (stripExprAnn a) (stripTarget x) (stripSelection s)
| LMember a x fi => LMember (stripExprAnn a) (stripTarget x) fi
| LConcat a xs => LConcat (stripExprAnn a) (stripTargets xs) end
with stripTargets (xs : LValueSeq) : LValueSeq := match xs with
| LNil => LNil | LCons x xs => LCons (stripTarget x) (stripTargets xs) end.

Lemma exprType_strip x : exprType (stripExpr x) = exprType x.
Proof. destruct x; reflexivity. Qed.
Lemma targetType_strip x : targetType (stripTarget x) = targetType x.
Proof. destruct x; reflexivity. Qed.
Lemma runConversion_strip d c v : runConversion d (stripConversion c) v = runConversion d c v.
Proof. reflexivity. Qed.

Lemma runExpr_strip_all d owner run env :
 (forall x, runExpr d owner run env (stripExpr x) = runExpr d owner run env x) /\
 (forall xs, runArgs d owner run env (stripExprs xs) = runArgs d owner run env xs) /\
 (forall s, runWindow d owner run env (stripSelection s) = runWindow d owner run env s).
Proof.
 apply Expr_all_ind; intros; cbn [stripExpr stripExprs stripSelection runExpr runArgs runWindow];
   fold (runExpr d owner run env) (runArgs d owner run env) (runWindow d owner run env);
   rewrite ?exprType_strip, ?runConversion_strip; cbn [exprType stripExprAnn result_type];
   repeat match goal with H : _ = _ |- _ => rewrite H end; reflexivity.
Qed.
Theorem runExpr_strip : forall d owner run env x,
 runExpr d owner run env (stripExpr x) = runExpr d owner run env x.
Proof. intros; apply (proj1 (runExpr_strip_all d owner run env)). Qed.
Lemma runWindow_strip d owner run env s :
 runWindow d owner run env (stripSelection s) = runWindow d owner run env s.
Proof. apply (proj2 (proj2 (runExpr_strip_all d owner run env))). Qed.
Lemma resolveTarget_strip_all d owner run env :
 (forall x, resolveTarget d owner run env (stripTarget x) = resolveTarget d owner run env x) /\
 (forall xs, resolveTargets d owner run env (stripTargets xs) = resolveTargets d owner run env xs).
Proof.
 apply LValue_all_ind; intros; cbn [stripTarget stripTargets resolveTarget resolveTargets];
 fold (resolveTarget d owner run env) (resolveTargets d owner run env);
 rewrite ?targetType_strip, ?runWindow_strip; cbn [targetType targetView exprType stripExprAnn];
 repeat match goal with H : _ = _ |- _ => rewrite H end; reflexivity.
Qed.
Theorem resolveTarget_strip : forall d owner run env x,
 resolveTarget d owner run env (stripTarget x) = resolveTarget d owner run env x.
Proof. intros; apply (proj1 (resolveTarget_strip_all d owner run env)). Qed.

Fixpoint stripCaptured (x : CapturedInput) := match x with
| CapturedOld t => CapturedOld t
| CapturedConvert c x => CapturedConvert (stripConversion c) (stripCaptured x) end.
Fixpoint stripCompound (x : CompoundContext) := match x with
| CompoundBinary a op x y => CompoundBinary (stripExprAnn a) op (stripCaptured x) (stripExpr y)
| CompoundConvert c x => CompoundConvert (stripConversion c) (stripCompound x) end.
Definition stripRhs r := match r with
| DirectRhs x => DirectRhs (stripExpr x)
| CompoundRhs x => CompoundRhs (stripCompound x) end.
Definition stripAssignment a := Build_Assignment (stripAnn (assignment_ann a))
 (assignment_kind a) (stripTarget (assignment_target a)) (stripRhs (assignment_rhs a)).
Definition stripLabel l := match l with
| ValueLabel x => ValueLabel (stripExpr x) | MaskLabel m => MaskLabel m end.
Definition stripLabels (ls : NonEmpty CaseLabel) :=
 Build_NonEmpty _ (stripLabel (ne_head ls)) (map stripLabel (ne_tail ls)).

Fixpoint stripStmt (s : Stmt) : Stmt := match s with
| SNull a => SNull (stripAnn a)
| SBlock a sc _ xs => SBlock (stripAnn a) sc UnnamedBlock (stripStmts xs)
| SDeclare a i x => SDeclare (stripAnn a) i (option_map stripExpr x)
| SAssign a => SAssign (stripAssignment a)
| SIncDec a x op f c => SIncDec (stripAnn a) (stripTarget x) op f (stripConversion c)
| SIf a q x y no => SIf (stripAnn a) q (stripExpr x) (stripStmt y) (option_map stripStmt no)
| SCase a m q x arms => SCase (stripAnn a) m q (stripExpr x) (stripArms arms)
| SFor a sc init stop steps body => SFor (stripAnn a) sc (stripStmts init)
    (option_map stripExpr stop) (stripStmts steps) (stripStmt body)
| SForeach a sc x dims body => SForeach (stripAnn a) sc (stripExpr x) dims (stripStmt body)
| SRepeat a x body => SRepeat (stripAnn a) (stripExpr x) (stripStmt body)
| SReturn a x => SReturn (stripAnn a) (option_map stripExpr x) end
with stripStmts (xs : StmtSeq) : StmtSeq := match xs with
| SNil => SNil | SCons s xs => SCons (stripStmt s) (stripStmts xs) end
with stripArms (xs : CaseArmSeq) : CaseArmSeq := match xs with
| CANil => CANil
| CACons a ls s xs => CACons (stripAnn a) (stripLabels ls) (stripStmt s) (stripArms xs)
| CADefault a s xs => CADefault (stripAnn a) (stripStmt s) (stripArms xs) end.

Definition stripEvent e := Build_EdgeEvent (event_symbol e) (event_edge e) stripOrigin.
Definition stripTrigger t := match t with
| CombinationalTrigger => CombinationalTrigger
| ClockTrigger i edge _ => ClockTrigger i edge stripOrigin
| ExplicitEvents es => ExplicitEvents
    (Build_NonEmpty _ (stripEvent (ne_head es)) (map stripEvent (ne_tail es)))
| InitialTrigger => InitialTrigger end.
Definition stripProcess p := Build_Process (process_owner p) (process_scope p)
 (process_keyword p) (stripTrigger (process_trigger p)) (stripStmt (process_body p))
 (stripAnn (process_ann p)).

Lemma inputType_strip x : inputType (stripCaptured x) = inputType x.
Proof. destruct x; reflexivity. Qed.
Lemma capturedType_strip x : capturedType (stripCaptured x) = capturedType x.
Proof. induction x; cbn; auto. Qed.
Lemma operation_strip x : operation (stripCompound x) = operation x.
Proof. induction x; cbn; rewrite ?capturedType_strip; auto. Qed.
Lemma castResult_strip d c r : castResult d (stripConversion c) r = castResult d c r.
Proof. reflexivity. Qed.
Lemma runCaptured_strip d old x : runCaptured d old (stripCaptured x) = runCaptured d old x.
Proof. induction x; cbn [stripCaptured runCaptured]; rewrite ?IHx, ?castResult_strip; reflexivity. Qed.
Lemma runCompound_strip d owner run env old x :
 runCompound d owner run env old (stripCompound x) = runCompound d owner run env old x.
Proof.
 induction x; cbn [stripCompound runCompound];
 rewrite ?runCaptured_strip, ?inputType_strip, ?runExpr_strip, ?IHx, ?castResult_strip; reflexivity.
Qed.
Lemma runRhs_strip d owner run env addr r :
 runRhs d owner run env addr (stripRhs r) = runRhs d owner run env addr r.
Proof. destruct r; cbn [stripRhs runRhs]; rewrite ?runExpr_strip, ?runCompound_strip; reflexivity. Qed.
Lemma rhsFormb_strip a : rhsFormb (stripAssignment a) = rhsFormb a.
Proof.
 destruct a as [ann k t r]; destruct r; cbn [stripAssignment stripRhs rhsFormb assignment_rhs assignment_kind assignment_target];
 rewrite ?operation_strip; change (exprType (targetView (stripTarget t))) with (targetType (stripTarget t));
 rewrite ?targetType_strip; reflexivity.
Qed.
Lemma captureWrite_strip d owner run env s :
 captureWrite d owner run env (stripStmt s) = captureWrite d owner run env s.
Proof.
 destruct s; cbn [stripStmt captureWrite stripAssignment assignment_target assignment_rhs];
 rewrite ?resolveTarget_strip; try reflexivity.
 destruct (resolveTarget d owner run env (assignment_target assignment)); cbn [next];
 rewrite ?runRhs_strip; reflexivity.
Qed.
Lemma issueWrite_strip d owner run env s k :
 issueWrite d owner run env (stripStmt s) k = issueWrite d owner run env s k.
Proof. unfold issueWrite; rewrite captureWrite_strip; reflexivity. Qed.
Lemma declareLocal_strip d owner run env i x :
 declareLocal d owner run env i (option_map stripExpr x) = declareLocal d owner run env i x.
Proof.
 unfold declareLocal; destruct x; cbn [option_map]; rewrite ?runExpr_strip; reflexivity.
Qed.
Lemma forTest_strip d owner run x j env :
 forTest d owner run (option_map stripExpr x) j env = forTest d owner run x j env.
Proof. destruct x; cbn [option_map forTest]; rewrite ?runExpr_strip; reflexivity. Qed.

Definition stripTest t := match t with
| Guard x => Guard (stripExpr x) | Labels ls => Labels (stripLabels ls) end.
Definition stripChoices (cs : Choices) : Choices :=
 (map (fun ts => (stripTest (fst ts), stripStmt (snd ts))) (fst cs), option_map stripStmt (snd cs)).
Lemma alternatives_strip s : alternatives (stripStmt s) = stripChoices (alternatives s).
Proof.
 induction s using Stmt_mut with
 (P0 := fun _ => True) (P1 := fun _ => True); intros; try exact I;
 try (destruct qualifier); cbn [stripStmt alternatives stripChoices prependTest fst snd option_map]; try reflexivity.
 destruct else_branch; cbn [option_map alternatives stripChoices prependTest fst snd] in *; try reflexivity.
 inversion H; subst. rewrite H1.
 destruct (alternatives s0); reflexivity.
Qed.
Lemma branches_strip x y no :
 branches (stripExpr x) (stripStmt y) (option_map stripStmt no) = stripChoices (branches x y no).
Proof.
 unfold branches. destruct no; cbn [option_map]; rewrite ?alternatives_strip;
 unfold stripChoices, prependTest; cbn; reflexivity.
Qed.
Lemma cases_strip xs : cases (stripArms xs) = stripChoices (cases xs).
Proof.
 induction xs; cbn [stripArms cases]; try reflexivity;
 rewrite IHxs; unfold stripChoices, prependTest; cbn; reflexivity.
Qed.
Lemma runLabel_strip d owner run env m a l :
 runLabel d owner run env m a (stripLabel l) = runLabel d owner run env m a l.
Proof. destruct m, l; cbn [stripLabel runLabel]; rewrite ?runExpr_strip; reflexivity. Qed.
Lemma runItem_strip d owner run env m a ls :
 runItem d owner run env m a (map stripLabel ls) = runItem d owner run env m a ls.
Proof. induction ls; cbn [map runItem]; rewrite ?runLabel_strip, ?IHls; reflexivity. Qed.
Lemma runTest_strip d owner run env sel t :
 runTest d owner run env sel (stripTest t) = runTest d owner run env sel t.
Proof.
 destruct sel as [[m a]|], t; cbn [stripTest runTest stripLabels items ne_head ne_tail map];
 try (destruct n as [h tail]; cbn [items stripLabels ne_head ne_tail runItem]);
 rewrite ?runLabel_strip, ?runItem_strip, ?runExpr_strip; reflexivity.
Qed.
Lemma choose_strip d owner run env sel q xs fallback found :
 choose d owner run env sel q
   (map (fun ts => (stripTest (fst ts),stripStmt (snd ts))) xs)
   (option_map stripStmt fallback) (option_map stripStmt found) =
 next (choose d owner run env sel q xs fallback found) (fun s => Done (option_map stripStmt s)).
Proof.
 revert found; induction xs as [|[t s] xs IH]; intro found.
 - cbn [map]. destruct found, fallback; cbn [choose option_map]; try reflexivity.
   destruct (totalChoice q); reflexivity.
 - cbn [map fst snd choose]; rewrite runTest_strip.
   destruct (runTest d owner run env sel t) as [hit| | | |]; cbn [next]; try reflexivity.
   destruct hit; [destruct (exclusive q); [destruct found|]|]; cbn [option_map]; auto.
 apply (IH (Some s)).
Qed.

Lemma branch_strip d owner run step
 (Hstep : forall s e, step (stripStmt s) e = step s e) sel q cs env :
 branch d owner run step sel q (stripChoices cs) env = branch d owner run step sel q cs env.
Proof.
 unfold branch, stripChoices; cbn [fst snd].
 pose proof (choose_strip d owner run env sel q (fst cs) (snd cs) None) as HC.
 cbn [option_map] in HC. rewrite HC.
 destruct (choose d owner run env sel q (fst cs) (snd cs) None) as [chosen| | | |]; cbn [next]; try reflexivity.
 destruct chosen; cbn [option_map]; auto.
Qed.
Lemma runSeq_strip step (Hstep : forall s e, step (stripStmt s) e = step s e) xs env :
 runSeq step (stripStmts xs) env = runSeq step xs env.
Proof.
 revert env; induction xs; intro env; cbn [stripStmts runSeq]; try reflexivity.
 unfold followedBy; rewrite Hstep. destruct (step head env) as [out| | | |]; cbn [next]; try reflexivity.
 destruct out as [[e|v] ws]; cbn; rewrite ?IHxs; reflexivity.
Qed.
Lemma iterate_ext test test' body body'
 (Ht : forall j e, test j e = test' j e)
 (Hb : forall e, body e = body' e) n j env :
 iterate test body n j env = iterate test' body' n j env.
Proof.
 revert j env; induction n; intros; cbn [iterate]; rewrite Ht;
 destruct (test' j env) as [start| | | |]; cbn [next]; try reflexivity;
 destruct start as [e|]; try reflexivity; unfold followedBy; rewrite Hb;
 destruct (body' e) as [out| | | |]; cbn [next]; try reflexivity;
 destruct out as [[mid|v] ws]; cbn; rewrite ?IHn; reflexivity.
Qed.

Lemma execute_strip d owner run step
 (Hstep : forall s e, step (stripStmt s) e = step s e) n s env :
 execute d owner run step n (stripStmt s) env = execute d owner run step n s env.
Proof.
 destruct s; cbn [stripStmt execute];
 rewrite ?runSeq_strip, ?declareLocal_strip, ?rhsFormb_strip,
   ?runExpr_strip, ?exprType_strip, ?branches_strip, ?cases_strip,
   ?branch_strip; try assumption; try reflexivity.
 - cbn [stripAssignment assignment_kind].
   destruct (rhsFormb assignment); [exact (issueWrite_strip d owner run env (SAssign assignment) (assignment_kind assignment))|reflexivity].
 - change ((issueWrite d owner run env (stripStmt (SIncDec ann target op form conversion)) Blocking) = issueWrite d owner run env (SIncDec ann target op form conversion) Blocking).
   apply issueWrite_strip.
 - destruct (runExpr d owner run env selector) as [v| | | |]; cbn [next]; try reflexivity.
   destruct (packedValue v); cbn [next]; try reflexivity.
   apply branch_strip; exact Hstep.
 - unfold followedBy. rewrite (runSeq_strip step Hstep init env).
   destruct (runSeq step init env) as [out| | | |]; cbn [next]; try reflexivity.
   destruct out as [[mid|v] ws]; cbn; try reflexivity.
   erewrite iterate_ext; [reflexivity| |].
   + intros; apply forTest_strip.
   + intro e. unfold followedBy. rewrite Hstep.
     destruct (step s e) as [out| | | |]; cbn [next]; try reflexivity.
     destruct out as [[mid'|v'] ws']; cbn; rewrite ?(runSeq_strip step Hstep); reflexivity.
 - eapply iterate_ext; [reflexivity|intros; apply Hstep].
 - destruct (runExpr d owner run env count) as [v| | | |]; cbn [next]; try reflexivity.
   destruct (Operators.asIndex d (exprType count) v); cbn [next]; try reflexivity.
   eapply iterate_ext; [reflexivity|intros; apply Hstep].
 - destruct value; cbn [option_map]; rewrite ?runExpr_strip; reflexivity.
Qed.

Theorem runStmt_strip : forall d owner h s e,
 runStmt d owner h (stripStmt s) e = runStmt d owner h s e.
Proof.
 intros d owner h; induction h; intros s e; [reflexivity|].
 cbn [runStmt]. apply execute_strip. exact IHh.
Qed.
Theorem activate_strip : forall d h p e,
 activate d h (stripProcess p) e = activate d h p e.
Proof. intros. unfold activate, stripProcess; cbn. apply runStmt_strip. Qed.
