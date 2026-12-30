Require Export Cyclith.Activation.Masked.Address.
Import ListNotations.
Local Open Scope Z_scope.
Section Capture.
Context (d : TypedDesign) (owner : InstanceId) (run : Runner) (env : PartialEnv).
Fixpoint runCompound old ctx := match ctx with
  | CompoundBinary ann op x y => atType d (result_type ann)
      (take u <- runCaptured d old x; take a <- packedValue u;
       take p <- require (packedAtb d (inputType x));
       take t <- evalDemand d owner run env y; take b <- packedValue t;
       take z <- safe (binary op p a b); Done (VBits z))
  | CompoundConvert cv inner => castResult d cv (runCompound old inner) end.
Definition runRhs addr rhs := match rhs with
  | DirectRhs x => evalDemand d owner run env x
  | CompoundRhs ctx => runCompound (readAddress env addr) ctx end.
Definition runUpdate addr op :=
  take v <- readAddress env addr; take x <- packedValue v;
  Done (VBits (atInput x (match op with Increment => Z.succ (raw x) | Decrement => Z.pred (raw x) end))).

(* The saved pair is independent of later index changes. Scheduling is
   separate: the caller retains the statement's assignment kind. *)
Definition capturePartialWrite stmt : Result (Address * Value) := match stmt with
  | SAssign a => take addr <- resolvePartialTarget d owner run env (assignment_target a);
      take v <- runRhs addr (assignment_rhs a); Done (addr,v)
  | SIncDec _ target op _ _ => take addr <- resolvePartialTarget d owner run env target;
      take v <- runUpdate addr op; Done (addr,v)
  | _ => Invalid end.
End Capture.
