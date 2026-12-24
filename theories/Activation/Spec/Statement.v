From Stdlib Require Import FMapPositive.
Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap Cyclith.Activation.Exec.Address.
Require Import Cyclith.Activation.Spec.Storage Cyclith.Activation.Spec.Operands Cyclith.Activation.Spec.Operators Cyclith.Activation.Spec.Eval Cyclith.Activation.Spec.Address Cyclith.Activation.Spec.Deposit Cyclith.Activation.Spec.Assignment Cyclith.Activation.Spec.Control.
Import ListNotations.
Local Open Scope Z_scope.

(* Stored is an observation, not a transition: in particular lane reads
   cannot distinguish every missing or empty array. Specify the new packed
   leaf by its lanes and use 's structural update for the enclosing value. *)
Definition Replaces e w after :=
  let s := region w in let y := payload w in let lo := startBit s in
  exists x z, readLeaf e (leaf s) = Some x /\ szWidth y = spanWidth s /\
    0 <= lo /\ bitLimit s <= Z.pos (szWidth x) /\ szWidth z = szWidth x /\
    (forall i, 0 <= i < Z.pos (szWidth x) -> lane (szValue z) i =
      if (lo <=? i) && (i <? bitLimit s) then lane (szValue y) (i-lo) else lane (szValue x) i) /\
    writeLeaf e (leaf s) z = Some after.
Fixpoint Deposits e ws after : Prop := match ws with
  | [] => after = e
  | w :: rest => exists mid, Replaces e w mid /\ Deposits mid rest after end.
Definition Stores e a v after := match a with
  | RootAt l k => ValueFits l v /\ after = bind e k v
  | _ => exists ws, Placement a v ws /\ Deposits e ws after end.

(* IEEE §§6.21, 10.5. An automatic declaration starts a new lifetime,
   including during evaluation of its initializer. Absence is not zero. *)
Definition forgetLocal e i := Build_Env (own e) (PositiveMap.remove (symbolKey i) (locals e)).
Definition Declares d owner body e i init after := exists s,
  table_lookup symbol_id_eq_dec i (symbol_table d) = Some s /\
  match symbol_lifetime s, init with
  | StaticLifetime, None => after = e
  | StaticLifetime, Some _ => False
  | AutomaticLifetime, None => after = forgetLocal e i
  | AutomaticLifetime, Some x => exists v,
      Eval d owner body (forgetLocal e i) x v /\ after = bind (forgetLocal e i) (LocalSlot i) v end.

(* IEEE §§4.6, 4.9.3–4, 10.4. Issued writes are in source order.
   Blocking statements publish immediately in this activation only. *)
Definition Writes := list (Address * Value).
Definition Issues d owner body e s kind out (ws : Writes) := exists a v,
  Captures d owner body e s a v /\ match kind with
  | Blocking => exists after, Stores e a v after /\ out = FellThrough after /\ ws = []
  | Nonblocking => out = FellThrough e /\ ws = [(a,v)] end.
Fixpoint Commits e (ws : Writes) after : Prop := match ws with
  | [] => after = e
  | (a,v) :: tail => exists mid, Stores e a v mid /\ Commits mid tail after end.

(* A successful step either finishes the subroutine or leaves an environment
   for the next step. The log always follows dynamic execution order. *)
Definition Action := Env -> Exit -> Writes -> Prop.
Definition Step := Stmt -> Action.
Definition Skip : Action := fun e out ws => out = FellThrough e /\ ws = [].
Definition Then (a b : Action) : Action := fun e out ws =>
  exists first prefix, a e first prefix /\ match first with
    | Returned v => out = Returned v /\ ws = prefix
    | FellThrough mid => exists rest, b mid out rest /\ ws = prefix ++ rest end.
Fixpoint ExecutesSeq (step : Step) xs : Action := match xs with
  | SNil => Skip | SCons s tail => Then (step s) (ExecutesSeq step tail) end.

(* One test yields either termination or the view for the next iteration.
   The index counts completed iterations, not the value of a loop variable. *)
Definition TestAt := N -> Env -> option Env -> Prop.
Fixpoint Iterates (test : TestAt) (iteration : Action) (n : nat) (j : N) : Action :=
  fun e out ws => exists next, test j e next /\ match next with
    | None => Skip e out ws
    | Some start => match n with
      | O => False
      | S m => Then iteration (Iterates test iteration m (N.succ j)) start out ws end end.
Definition ForTest d owner body stop : TestAt := fun _ e next => match stop with
  | None => next = Some e
  | Some x => exists a, Eval d owner body e x (VBits a) /\ next = if nonzero a then Some e else None end.
Definition RepeatTest count : TestAt := fun j e next =>
  next = if N.ltb j count then Some e else None.
Definition EachTest d dims : TestAt := fun j e next =>
  if N.ltb j (visits dims) then exists start, visit d dims j e = Some start /\ next = Some start
  else next = None.

Section Statements.
Context (d : TypedDesign) (owner : InstanceId) (body : Body) (step : Step).
Definition Branch sel q (cs : Choices) : Action := fun e out ws => exists selected,
  Selects d owner body e sel q (fst cs) (snd cs) None selected /\
  match selected with Some s => step s e out ws | None => Skip e out ws end.
(* §§9.3.1, 12.4–8, 13.4.1. The for step belongs to the continuation,
   so a return skips it. Repeat samples only once, even if the body writes x. *)
Definition Executes n s : Action := fun e out ws => match s with
  | SNull _ => Skip e out ws
  | SBlock _ _ _ xs => ExecutesSeq step xs e out ws
  | SDeclare _ i init => exists after, Declares d owner body e i init after /\ Skip after out ws
  | SAssign a => RhsForm a /\ Issues d owner body e s (assignment_kind a) out ws
  | SIncDec _ _ _ _ _ => Issues d owner body e s Blocking out ws
  | SIf _ q x yes no => Branch None q (branches x yes no) e out ws
  | SCase _ mode q x arms => exists a, Eval d owner body e x (VBits a) /\
      Branch (Some (mode,a)) q (cases arms) e out ws
  | SFor _ _ init stop steps loop => Then (ExecutesSeq step init)
      (Iterates (ForTest d owner body stop) (Then (step loop) (ExecutesSeq step steps)) n 0%N) e out ws
  | SForeach _ _ _ dims loop => Iterates (EachTest d dims) (step loop) n 0%N e out ws
  | SRepeat _ x loop => exists a p, Eval d owner body e x (VBits a) /\
      packedAtb d (exprType x) = Some p /\
      Iterates (RepeatTest (Z.to_N (integer p a))) (step loop) n 0%N e out ws
  | SReturn _ (Some x) => exists v, Eval d owner body e x v /\ out = Returned v /\ ws = []
  | SReturn _ None => False end.
End Statements.

(* Finite derivations: at each height the premise for every smaller body
   and nested statement is the preceding relation. Siblings share a bound. *)
Definition FunctionStep (step : Step) : Body := fun f e out => step (function_body f) e out [].
Fixpoint Derives d owner (height : nat) : Step := match height with
  | O => fun _ _ _ _ => False
  | S n => let sub := Derives d owner n in Executes d owner (FunctionStep sub) sub n end.
Definition FiniteExecution d owner s e out ws := exists h, Derives d owner h s e out ws.

(* A lane observation at commit needs no intermediate environments. A
   whole binding replaces every observation of its slot, including absence. *)
Definition LaneUpdate (a : Address) v (key : LeafAddr) i (old new : option bool) := match a with
  | RootAt _ k => if sameSlot k (slot key) then new = readLane (bind emptyEnv k v) key i else new = old
  | _ => exists ws, Placement a v ws /\
      ((exists w, In w ws /\ Covers (region w) key i /\
        new = Some (lane (szValue (payload w)) (i - startBit (region w)))) \/
       ((forall w, In w ws -> ~ Covers (region w) key i) /\ new = old)) end.
Fixpoint LastLane (ws : Writes) key i old new : Prop := match ws with
  | [] => new = old
  | (a,v)::tail => exists mid, LaneUpdate a v key i old mid /\ LastLane tail key i mid new end.

Definition ExitEquiv x y := match x,y with
  | Returned a,Returned b => a = b
  | FellThrough e,FellThrough f => EnvEquiv e f
  | _,_ => False end.
Definition WritableLayout d owner (w : Address * Value) := match fst w with
  | RootAt l k => SlotLayout d owner k l | _ => True end.
