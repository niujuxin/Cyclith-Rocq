(* Erase diagnostic metadata only. The pure AST origin-stripping functions
   depend only on CoreWF. *)
Require Import Cyclith.Check.Core.CoreWF.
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
