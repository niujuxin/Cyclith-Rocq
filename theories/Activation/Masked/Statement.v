Require Export Cyclith.Activation.Masked.Control.
Import ListNotations.
Inductive PartialExit := PReturned : Value -> PartialExit | PFellThrough : PartialEnv -> PartialExit.
Fixpoint sharedAddress a := match a with
| RootAt _ (InstanceSlot _) => true | RootAt _ (LocalSlot _) => false
| Within _ b _ => sharedAddress b | Joined _ bs => sharedAddresses bs end
with sharedAddresses bs := match bs with NoMore => false | More a tail => sharedAddress a || sharedAddresses tail end.
Fixpoint visitPartial d dims (j : N) e : option PartialEnv := match dims with
  | [] => Some e
  | dim::tail => match iterator_symbol dim with
      | None => visitPartial d tail j e
      | Some i => match table_lookup symbol_id_eq_dec i (symbol_table d) with
        | None => None
        | Some s => match packedAtb d (symbol_type s) with
          | None => None
          | Some p => let n := visits tail in
              let z := indexAt (foreach_range dim) (N.div j n) in
              visitPartial d tail (N.modulo j n) (bindFull e (LocalSlot i) (VBits (number (packed_width p) z))) end end end end.

Definition Command := PartialEnv -> Result (PartialExit * (Writes * Writes)).
Definition Executor := Stmt -> Command.
Definition skip : Command := fun e => Done (PFellThrough e,([],[])).
Definition followedBy (a b : Command) : Command := fun e =>
  take first <- a e; match fst first with
  | PReturned _ => Done first
  | PFellThrough mid => take rest <- b mid; Done (fst rest,(fst (snd first) ++ fst (snd rest), snd (snd first) ++ snd (snd rest))) end.
Fixpoint runSeq (step : Executor) xs : Command := match xs with
  | SNil => skip | SCons s tail => followedBy (step s) (runSeq step tail) end.
Definition Probe := N -> PartialEnv -> Result (option PartialEnv).
Fixpoint iterate (test : Probe) (iteration : Command) (n : nat) (j : N) : Command := fun e =>
  take start <- test j e; match start with
  | None => skip e
  | Some mid => match n with
    | O => Exhausted
    | S m => followedBy iteration (iterate test iteration m (N.succ j)) mid end end.
Definition repeatTest count : Probe := fun j e => Done (if N.ltb j count then Some e else None).
Definition eachTest d dims : Probe := fun j e =>
  if N.ltb j (visits dims) then take mid <- require (visitPartial d dims j e); Done (Some mid)
  else Done None.

Section Statements.
Context (d : TypedDesign) (owner : InstanceId) (run : Runner).
Definition declareLocal e i init :=
  take s <- require (table_lookup symbol_id_eq_dec i (symbol_table d));
  match symbol_lifetime s with
  | StaticLifetime => match init with None => Done e | Some _ => Invalid end
  | AutomaticLifetime => let start := forgetPartial e i in match init with
      | None => Done start
      | Some x => take v <- evalDemand d owner run start x; Done (bindFull start (LocalSlot i) v) end end.
Definition issueWrite e s kind : Result (PartialExit * (Writes * Writes)) :=
  take w <- capturePartialWrite d owner run e s;
  match kind with
  | Blocking => take after <- store d e (fst w) (snd w); Done (PFellThrough after,(if sharedAddress (fst w) then [w] else [],[]))
  | Nonblocking => Done (PFellThrough e,([],[w])) end.

Definition forTest stop : Probe := fun _ e => match stop with
  | None => Done (Some e)
  | Some x => take v <- evalDemand d owner run e x; take a <- packedValue v;
      Done (if nonzero a then Some e else None) end.
Context (step : Executor).
Definition branch sel q (cs : Choices) : Command := fun e =>
  take choice <- choosePartial d owner run e sel q (fst cs) (snd cs) None;
  match choice with Some s => step s e | None => skip e end.
Definition execute n s : Command := fun e => match s with
  | SNull _ => skip e
  | SBlock _ _ _ xs => runSeq step xs e
  | SDeclare _ i init => take after <- declareLocal e i init; skip after
  | SAssign a => if rhsFormb a then issueWrite e s (assignment_kind a) else Invalid
  | SIncDec _ _ _ _ _ => issueWrite e s Blocking
  | SIf _ q x yes no => branch None q (branches x yes no) e
  | SCase _ mode q x arms => take v <- evalDemand d owner run e x; take a <- packedValue v;
      branch (Some (mode,a)) q (cases arms) e
  | SFor _ _ init stop steps loop => followedBy (runSeq step init)
      (iterate (forTest stop) (followedBy (step loop) (runSeq step steps)) n 0%N) e
  | SForeach _ _ _ dims loop => iterate (eachTest d dims) (step loop) n 0%N e
  | SRepeat _ x loop => take v <- evalDemand d owner run e x; take count <- asIndex d (exprType x) v;
      iterate (repeatTest (Z.to_N count)) (step loop) n 0%N e
  | SReturn _ (Some x) => take v <- evalDemand d owner run e x; Done (PReturned v,([],[]))
  | SReturn _ None => Invalid end.
End Statements.

Definition statementBody (step : Executor) : Runner := fun f e =>
  take result <- step (function_body f) (fullEnv e);
  match snd result with
  | ([],[]) => match fst result with
    | PReturned v => Done (Returned v)
    | PFellThrough after => Done (FellThrough (fullProjection after)) end
  | _ => Invalid end.
Fixpoint runStmtPartial d owner (height : nat) : Executor := match height with
| O => fun _ _ => Exhausted
| S n => let sub := runStmtPartial d owner n in execute d owner (statementBody sub) sub n end.
Definition runExpr d owner (height : nat) e x :=
 evalDemand d owner (statementBody (runStmtPartial d owner height)) e x.
Definition resolveTarget d owner height e target :=
 resolvePartialTarget d owner (statementBody (runStmtPartial d owner height)) e target.
Definition activate d height proc (e : PartialEnv) : Result (PartialEnv * Writes * Writes) :=
 take result <- runStmtPartial d (process_owner proc) height (process_body proc) (freshPartial e);
 match fst result with
 | PFellThrough after => Done ((after,fst (snd result)),snd (snd result))
 | PReturned _ => Invalid end.
