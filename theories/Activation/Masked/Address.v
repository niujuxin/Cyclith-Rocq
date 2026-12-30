Require Export Cyclith.Activation.Masked.Eval.
Import ListNotations.
Section Capture.
Context (d : TypedDesign) (owner : InstanceId) (run : Runner) (env : PartialEnv).
Fixpoint resolvePartialTarget (x : LValue) : Result Address :=
  take l <- require (shapeOf d (targetType x));
  match x with
  | LSymbol _ i => take k <- destination d owner i; Done (RootAt l k)
  | LSelect _ y s => take b <- resolvePartialTarget y; take w <- runWindow d owner run env s;
      take u <- locate d (targetType y) (addressLayout b) w; Done (Within l b u)
  | LMember _ y fi => take b <- resolvePartialTarget y; take u <- locateField d fi; Done (Within l b u)
  | LConcat _ ys => take bs <- resolvePartialTargets ys; Done (Joined l bs) end
with resolvePartialTargets (xs : LValueSeq) : Result Addresses := match xs with
  | LNil => Done NoMore
  | LCons x rest => take a <- resolvePartialTarget x; take tail <- resolvePartialTargets rest; Done (More a tail) end.
End Capture.
