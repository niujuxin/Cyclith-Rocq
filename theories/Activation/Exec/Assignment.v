Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap Cyclith.Activation.Exec.Conversion Cyclith.Activation.Exec.Operands Cyclith.Activation.Exec.Eval Cyclith.Activation.Exec.Address.
Require Import Cyclith.Activation.Spec.Operators Cyclith.Activation.Spec.Address.
Local Open Scope Z_scope.

(* node boundaries without constructing a replacement expression. *)
Definition atType d ty (r : Result Value) :=
  take l <- require (shapeOf d ty); take v <- r; checked l v.
Definition castResult d cv r := atType d (conversion_to cv)
  (take v <- r; take x <- packedValue v;
   take y <- require (runConversion d cv x); Done (VBits y)).

(* The type used by binary is the OUTERMOST converted left operand. *)
Definition inputType x := match x with
  | CapturedOld ty => ty | CapturedConvert cv _ => conversion_to cv end.
Fixpoint runCaptured d old x := match x with
  | CapturedOld _ => old
  | CapturedConvert cv inner => castResult d cv (runCaptured d old inner) end.

Section Capture.
Context (d : TypedDesign) (owner : InstanceId) (run : Runner) (env : Env).
Fixpoint runCompound old ctx := match ctx with
  | CompoundBinary ann op x y => atType d (result_type ann)
      (take u <- runCaptured d old x; take a <- packedValue u;
       take p <- require (packedAtb d (inputType x));
       take t <- runExpr d owner run env y; take b <- packedValue t;
       take z <- safe (binary op p a b); Done (VBits z))
  | CompoundConvert cv inner => castResult d cv (runCompound old inner) end.
Definition runRhs addr rhs := match rhs with
  | DirectRhs x => runExpr d owner run env x
  | CompoundRhs ctx => runCompound (readAddress env addr) ctx end.
Definition runUpdate addr op :=
  take v <- readAddress env addr; take x <- packedValue v;
  Done (VBits (atInput x (match op with Increment => Z.succ (raw x) | Decrement => Z.pred (raw x) end))).

(* The saved pair is independent of later index changes. Scheduling is
   separate: the caller retains the statement's assignment kind. *)
Definition captureWrite stmt : Result (Address * Value) := match stmt with
  | SAssign a => take addr <- resolveTarget d owner run env (assignment_target a);
      take v <- runRhs addr (assignment_rhs a); Done (addr,v)
  | SIncDec _ target op _ _ => take addr <- resolveTarget d owner run env target;
      take v <- runUpdate addr op; Done (addr,v)
  | _ => Invalid end.
End Capture.
