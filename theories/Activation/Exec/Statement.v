Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap Cyclith.Activation.Exec.Operands Cyclith.Activation.Exec.Operators Cyclith.Activation.Exec.Eval Cyclith.Activation.Exec.Deposit Cyclith.Activation.Exec.Assignment Cyclith.Activation.Exec.Control.
Require Import Cyclith.Activation.Spec.Operands Cyclith.Activation.Spec.Operators Cyclith.Activation.Spec.Control Cyclith.Activation.Spec.Statement.
Import ListNotations.

(* Replay captured destinations against commit-time storage. No target
   expression or RHS is evaluated here. *)
Fixpoint commitWrites e (ws : Writes) := match ws with
  | [] => Done e
  | (a,v) :: tail => take mid <- store e a v; commitWrites mid tail end.

Definition Command := Env -> Result (Exit * Writes).
Definition Executor := Stmt -> Command.
Definition skip : Command := fun e => Done (FellThrough e,[]).
Definition followedBy (a b : Command) : Command := fun e =>
  take first <- a e; match fst first with
  | Returned _ => Done first
  | FellThrough mid => take rest <- b mid; Done (fst rest,snd first ++ snd rest) end.
Fixpoint runSeq (step : Executor) xs : Command := match xs with
  | SNil => skip | SCons s tail => followedBy (step s) (runSeq step tail) end.
Definition Probe := N -> Env -> Result (option Env).
Fixpoint iterate (test : Probe) (iteration : Command) (n : nat) (j : N) : Command := fun e =>
  take start <- test j e; match start with
  | None => skip e
  | Some mid => match n with
    | O => Exhausted
    | S m => followedBy iteration (iterate test iteration m (N.succ j)) mid end end.
Definition repeatTest count : Probe := fun j e => Done (if N.ltb j count then Some e else None).
Definition eachTest d dims : Probe := fun j e =>
  if N.ltb j (visits dims) then take mid <- require (visit d dims j e); Done (Some mid)
  else Done None.

Section Statements.
Context (d : TypedDesign) (owner : InstanceId) (run : Runner).
Definition declareLocal e i init :=
  take s <- require (table_lookup symbol_id_eq_dec i (symbol_table d));
  match symbol_lifetime s with
  | StaticLifetime => match init with None => Done e | Some _ => Invalid end
  | AutomaticLifetime => let start := forgetLocal e i in match init with
      | None => Done start
      | Some x => take v <- runExpr d owner run start x; Done (bind start (LocalSlot i) v) end end.
Definition issueWrite e s kind : Result (Exit * Writes) :=
  take w <- captureWrite d owner run e s;
  match kind with
  | Blocking => take after <- store e (fst w) (snd w); Done (FellThrough after,[])
  | Nonblocking => Done (FellThrough e,[w]) end.

Definition forTest stop : Probe := fun _ e => match stop with
  | None => Done (Some e)
  | Some x => take v <- runExpr d owner run e x; take a <- packedValue v;
      Done (if nonzero a then Some e else None) end.
Context (step : Executor).
Definition branch sel q (cs : Choices) : Command := fun e =>
  take choice <- choose d owner run e sel q (fst cs) (snd cs) None;
  match choice with Some s => step s e | None => skip e end.
Definition execute n s : Command := fun e => match s with
  | SNull _ => skip e
  | SBlock _ _ _ xs => runSeq step xs e
  | SDeclare _ i init => take after <- declareLocal e i init; skip after
  | SAssign a => if rhsFormb a then issueWrite e s (assignment_kind a) else Invalid
  | SIncDec _ _ _ _ _ => issueWrite e s Blocking
  | SIf _ q x yes no => branch None q (branches x yes no) e
  | SCase _ mode q x arms => take v <- runExpr d owner run e x; take a <- packedValue v;
      branch (Some (mode,a)) q (cases arms) e
  | SFor _ _ init stop steps loop => followedBy (runSeq step init)
      (iterate (forTest stop) (followedBy (step loop) (runSeq step steps)) n 0%N) e
  | SForeach _ _ _ dims loop => iterate (eachTest d dims) (step loop) n 0%N e
  | SRepeat _ x loop => take v <- runExpr d owner run e x; take count <- asIndex d (exprType x) v;
      iterate (repeatTest (Z.to_N count)) (step loop) n 0%N e
  | SReturn _ (Some x) => take v <- runExpr d owner run e x; Done (Returned v,[])
  | SReturn _ None => Invalid end.
End Statements.

Definition statementBody (step : Executor) : Runner := fun f e =>
  take result <- step (function_body f) e;
  match snd result with [] => Done (fst result) | _ => Invalid end.
Fixpoint runStmt d owner (height : nat) : Executor := match height with
  | O => fun _ _ => Exhausted
  | S n => let sub := runStmt d owner n in execute d owner (statementBody sub) sub n end.
Definition activate d height proc e :=
  runStmt d (process_owner proc) height (process_body proc) (freshFrame e).
