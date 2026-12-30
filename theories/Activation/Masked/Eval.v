Require Export Cyclith.Activation.Masked.Storage.
Require Import Cyclith.Activation.Exec.Conversion.
Import ListNotations.
Fixpoint storageRooted x := match x with
| ERead _ _ => true | ESelect _ y _ | EMember _ y _ => storageRooted y | _ => false end.
Definition selectBase (rooted : bool) p := if rooted then Done p else
 take v <- demand p; Done (fullValue v).
Section Evaluation.
Context (d : TypedDesign) (owner : InstanceId) (body : Runner) (env : PartialEnv).
Fixpoint evalPartial (e : Expr) : Result PartialValue :=
  take l <- require (shapeOf d (exprType e));
  take v <- (match e with
  | EConstant _ c => take v <- materialize l (constant_payload c); Done (fullValue v)
  | ERead _ i =>
      take s <- require (table_lookup symbol_id_eq_dec i (symbol_table d));
      match static_value s with
      | Some c => take v <- materialize l (constant_payload c); Done (fullValue v)
      | None => take k <- require (slotOf owner i s); fetch (partialLookup env k) end
  | EConvert _ cv x => take pa <- evalPartial x; take a <- demand pa; take b <- packedValue a;
      take z <- require (runConversion d cv b); Done (fullValue (VBits z))
  | EUnary _ op x => take pa <- evalPartial x; take a <- demand pa; take b <- packedValue a; Done (fullValue (VBits (unary op b)))
  | EBinary _ op x y => take pu <- evalPartial x; take u <- demand pu; take a <- packedValue u;
      match short op a with
      | Some b => Done (fullValue (VBits (flag b)))
      | None => take p <- require (packedAtb d (exprType x));
          take pt <- evalPartial y; take t <- demand pt; take b <- packedValue t;
          take z <- safe (binary op p a b); Done (fullValue (VBits z)) end
  | EConditional _ c x y => take pu <- evalPartial c; take u <- demand pu; take a <- packedValue u;
      if nonzero a then evalPartial x else evalPartial y
  | EConcat _ xs => take vs <- runArgs xs; take z <- require (concatenate vs); Done (fullValue (VBits z))
  | EReplicate _ n x => take pa <- evalPartial x; take a <- demand pa;
      take z <- require (concatenate (repeat a (N.to_nat n))); Done (fullValue (VBits z))
  | ESelect _ x s => take raw <- evalPartial x; take p <- selectBase (storageRooted x) raw; take w <- runWindow s;
      take u <- locate d (exprType x) (match shapeOf d (exprType x) with Some l => l | None => l end) w;
      partialProject p u
  | EMember _ x fi => take raw <- evalPartial x; take p <- selectBase (storageRooted x) raw; take u <- locateField d fi; partialProject p u
  | ECall _ fn xs => take vs <- runArgs xs; take v <- invoke d body fn vs; Done (fullValue v)
  | EBuiltinValue _ op x => take pu <- evalPartial x; take u <- demand pu; take a <- packedValue u; Done (fullValue (VBits (builtin op a)))
  | EAggregate _ _ _ xs => take vs <- runArgs xs; take v <- require (aggregate l vs); Done (fullValue v)
  end); take x <- checked l (partialPayload v); Done (mkPartialValue x (knownMask v))
with runArgs (xs : ExprSeq) : Result (list Value) := match xs with
  | ENil => Done []
  | ECons x tail => take pa <- evalPartial x; take a <- demand pa; take vs <- runArgs tail; Done (a :: vs) end
with runWindow (s : Selection) : Result Window := match s with
  | FixedPart r => Done (Fixed r)
  | ElementIndex x => take pa <- evalPartial x; take a <- demand pa; take i <- asIndex d (exprType x) a; Done (Single i)
  | IndexedPartUp x n => take pa <- evalPartial x; take a <- demand pa; take i <- asIndex d (exprType x) a; Done (upward i n)
  | IndexedPartDown x n => take pa <- evalPartial x; take a <- demand pa; take i <- asIndex d (exprType x) a; Done (downward i n) end.
End Evaluation.


Definition evalDemand d owner body e x := take p <- evalPartial d owner body e x; demand p.
