Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap Cyclith.Activation.Exec.Conversion Cyclith.Activation.Exec.Operands Cyclith.Activation.Exec.Operators.
Require Import Cyclith.Activation.Spec.Operands Cyclith.Activation.Spec.Operators.
Import ListNotations.

Definition Runner := Function -> Env -> Result Exit.
Definition invoke d (body : Runner) fn vs :=
  take f <- require (table_lookup function_id_eq_dec fn (function_table d));
  match function_lifetime f with
  | StaticLifetime => Invalid
  | AutomaticLifetime =>
      if Nat.eqb (List.length (formals f)) (List.length vs) then
        take out <- body f (frame (formals f) vs); finishCall f out
      else Invalid end.

Section Evaluation.
Context (d : TypedDesign) (owner : InstanceId) (body : Runner) (env : Env).
Fixpoint runExpr (e : Expr) : Result Value :=
  take l <- require (shapeOf d (exprType e));
  take v <- (match e with
  | EConstant _ c => materialize l (constant_payload c)
  | ERead _ i => runRead d owner env i l
  | EConvert _ cv x => take a <- runExpr x; take b <- packedValue a;
      take z <- require (runConversion d cv b); Done (VBits z)
  | EUnary _ op x => take a <- runExpr x; take b <- packedValue a; Done (VBits (unary op b))
  | EBinary _ op x y => take u <- runExpr x; take a <- packedValue u;
      match short op a with
      | Some b => Done (VBits (flag b))
      | None => take p <- require (packedAtb d (exprType x));
          take t <- runExpr y; take b <- packedValue t;
          take z <- safe (binary op p a b); Done (VBits z) end
  | EConditional _ c x y => take u <- runExpr c; take a <- packedValue u;
      if nonzero a then runExpr x else runExpr y
  | EConcat _ xs => take vs <- runArgs xs; take z <- require (concatenate vs); Done (VBits z)
  | EReplicate _ n x => take a <- runExpr x;
      take z <- require (concatenate (repeat a (N.to_nat n))); Done (VBits z)
  | ESelect _ x s => take a <- runExpr x; take w <- runWindow s; selectValue d (exprType x) a w
  | EMember _ x fi => take u <- runExpr x; take a <- packedValue u; memberValue d fi a
  | ECall _ fn xs => take vs <- runArgs xs; invoke d body fn vs
  | EBuiltinValue _ op x => take u <- runExpr x; take a <- packedValue u; Done (VBits (builtin op a))
  | EAggregate _ _ _ xs => take vs <- runArgs xs; require (aggregate l vs)
  end); checked l v
with runArgs (xs : ExprSeq) : Result (list Value) := match xs with
  | ENil => Done []
  | ECons x tail => take a <- runExpr x; take vs <- runArgs tail; Done (a :: vs) end
with runWindow (s : Selection) : Result Window := match s with
  | FixedPart r => Done (Fixed r)
  | ElementIndex x => take a <- runExpr x; take i <- asIndex d (exprType x) a; Done (Single i)
  | IndexedPartUp x n => take a <- runExpr x; take i <- asIndex d (exprType x) a; Done (upward i n)
  | IndexedPartDown x n => take a <- runExpr x; take i <- asIndex d (exprType x) a; Done (downward i n) end.
End Evaluation.

(* Concrete automatic functions with expression returns. The bound is
   consumed only on entering a body, never on an argument or sibling. *)
Fixpoint returnBody d owner (depth : nat) : Runner := match depth with
  | O => fun _ _ => Exhausted
  | S n => fun f env => match function_body f with
    | SReturn _ (Some x) => take v <- runExpr d owner (returnBody d owner n) env x; Done (Returned v)
    | _ => Invalid end end.
Definition evaluate d owner depth := runExpr d owner (returnBody d owner depth).
