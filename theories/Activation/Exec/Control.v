Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap Cyclith.Activation.Exec.Operands Cyclith.Activation.Exec.Eval.
Require Import Cyclith.Activation.Spec.Bits Cyclith.Activation.Spec.Operators Cyclith.Activation.Spec.Control.
Import ListNotations.

Section Choice.
Context (d : TypedDesign) (owner : InstanceId) (run : Runner) (e : Env).
Definition runLabel mode a l := match mode,l with
  | ExactCase,ValueLabel x => take v <- runExpr d owner run e x;
      take y <- packedValue v; Done (szEqb a y)
  | StaticCaseZ,MaskLabel m => Done (masked (toLSB (szValue a)) (care_bits m) (value_bits m))
  | _,_ => Invalid end.
Fixpoint runItem mode a ls := match ls with
  | [] => Done false
  | l::tail => take hit <- runLabel mode a l; if hit then Done true else runItem mode a tail end.
Definition runTest selector t := match selector,t with
  | None,Guard x => take v <- runExpr d owner run e x; take a <- packedValue v; Done (nonzero a)
  | Some (mode,a),Labels ls => runItem mode a (items ls)
  | _,_ => Invalid end.
Fixpoint choose selector q (xs : list (Test * Stmt)) fallback found : Result (option Stmt) :=
  match xs with
  | [] => match found,fallback with
      | Some _,_ => Done found | None,Some _ => Done fallback
      | None,None => if totalChoice q then Unsafe else Done None end
  | (t,s)::tail => take hit <- runTest selector t;
      if hit then if exclusive q then match found with
        | None => choose selector q tail fallback (Some s)
        | Some _ => Unsafe end else Done (Some s)
      else choose selector q tail fallback found end.
End Choice.
