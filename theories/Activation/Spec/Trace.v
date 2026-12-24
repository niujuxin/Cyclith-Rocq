From Stdlib Require Import List.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Exec.Statement.
Require Import Cyclith.Activation.Spec.Control.
Require Import Cyclith.Activation.Spec.Eval.
Require Import Cyclith.Activation.Spec.Operators.
Require Import Cyclith.Activation.Spec.Statement.
Require Import Cyclith.Activation.Spec.Assignment.
Require Import Cyclith.Activation.Spec.Operands.
Require Import Cyclith.IR.Expr.
Require Import Cyclith.Activation.Spec.Address Cyclith.Activation.Exec.Value.
Import ListNotations.

(* A dynamic write event retains the target and value captured at execution
   time. Blocking events are included even though native Writes omits them. *)
Inductive TraceWriteKind := EventBlocking | EventNonblocking.
Definition WriteEvent := (TraceWriteKind * Address * Value)%type.
Definition Trace := list WriteEvent.

Definition TracedIssues d owner body e s kind out ws events :=
  exists a v,
    Captures d owner body e s a v /\
    match kind with
    | Blocking => exists after,
        Stores e a v after /\ out = FellThrough after /\ ws = [] /\
        events = [(EventBlocking,a,v)]
    | Nonblocking =>
        out = FellThrough e /\ ws = [(a,v)] /\
        events = [(EventNonblocking,a,v)]
    end.

Theorem traced_issues_projects d owner body e s kind out ws events :
  TracedIssues d owner body e s kind out ws events ->
  Issues d owner body e s kind out ws.
Proof.
  intros [a [v [capture result]]]. exists a, v. split; [exact capture|].
  destruct kind; simpl in result.
  - destruct result as [after [stores [outEq [writesEq _]]]].
    exists after. repeat split; assumption.
  - destruct result as [outEq [writesEq _]]. split; assumption.
Qed.

(* Statement traces record issued writes, including immediate blocking stores.
   Expression/function evaluation keeps Cyclith's existing Body relation: these
   events describe statement activation, not a new expression semantics. *)
Definition TracedAction := Env -> Exit -> Writes -> Trace -> Prop.
Definition TracedStep := Stmt -> TracedAction.
Definition TracedSkip : TracedAction := fun e out ws events =>
  Skip e out ws /\ events = [].
Definition TracedThen (a b : TracedAction) : TracedAction :=
  fun e out ws events => exists first prefix before,
    a e first prefix before /\ match first with
    | Returned v => out = Returned v /\ ws = prefix /\ events = before
    | FellThrough mid => exists rest after,
        b mid out rest after /\ ws = prefix ++ rest /\ events = before ++ after
    end.
Fixpoint TracedExecutesSeq (step : TracedStep) xs : TracedAction :=
  match xs with
  | SNil => TracedSkip
  | SCons s tail => TracedThen (step s) (TracedExecutesSeq step tail)
  end.
Fixpoint TracedIterates (test : TestAt) (iteration : TracedAction)
    (n : nat) (j : N) : TracedAction := fun e out ws events =>
  exists next, test j e next /\ match next with
  | None => TracedSkip e out ws events
  | Some start => match n with
    | O => False
    | S m => TracedThen iteration
        (TracedIterates test iteration m (N.succ j)) start out ws events
    end
  end.

Section TracedStatements.
Context (d : TypedDesign) (owner : InstanceId) (body : Body) (step : TracedStep).
Definition TracedBranch sel q (cs : Choices) : TracedAction :=
  fun e out ws events => exists selected,
    Selects d owner body e sel q (fst cs) (snd cs) None selected /\
    match selected with
    | Some s => step s e out ws events
    | None => TracedSkip e out ws events
    end.
Definition TracedExecutes n s : TracedAction := fun e out ws events =>
  match s with
  | SNull _ => TracedSkip e out ws events
  | SBlock _ _ _ xs => TracedExecutesSeq step xs e out ws events
  | SDeclare _ i init => exists after,
      Declares d owner body e i init after /\ TracedSkip after out ws events
  | SAssign a => RhsForm a /\
      TracedIssues d owner body e s (assignment_kind a) out ws events
  | SIncDec _ _ _ _ _ => TracedIssues d owner body e s Blocking out ws events
  | SIf _ q x yes no => TracedBranch None q (branches x yes no) e out ws events
  | SCase _ mode q x arms => exists a, Eval d owner body e x (VBits a) /\
      TracedBranch (Some (mode,a)) q (cases arms) e out ws events
  | SFor _ _ init stop steps loop => TracedThen (TracedExecutesSeq step init)
      (TracedIterates (ForTest d owner body stop)
        (TracedThen (step loop) (TracedExecutesSeq step steps)) n 0%N) e out ws events
  | SForeach _ _ _ dims loop =>
      TracedIterates (EachTest d dims) (step loop) n 0%N e out ws events
  | SRepeat _ x loop => exists a p, Eval d owner body e x (VBits a) /\
      packedAtb d (exprType x) = Some p /\
      TracedIterates (RepeatTest (Z.to_N (integer p a))) (step loop) n 0%N e out ws events
  | SReturn _ (Some x) => exists v,
      Eval d owner body e x v /\ out = Returned v /\ ws = [] /\ events = []
  | SReturn _ None => False
  end.
End TracedStatements.

Fixpoint TracedDerives d owner (height : nat) : TracedStep :=
  match height with
  | O => fun _ _ _ _ _ => False
  | S n => TracedExecutes d owner (FunctionStep (Derives d owner n))
      (TracedDerives d owner n) n
  end.
Definition TracedFiniteExecution d owner s e out ws events :=
  exists h, TracedDerives d owner h s e out ws events.

Definition TracedActivation d h (p : Process) e out ws events :=
  TracedDerives d (process_owner p) h (process_body p)
    (freshFrame e) out ws events.

Theorem traced_issues_retains_event d owner body e s kind out ws events :
  TracedIssues d owner body e s kind out ws events ->
  exists a v,
    Captures d owner body e s a v /\
    events = [(match kind with Blocking => EventBlocking | Nonblocking => EventNonblocking end,a,v)].
Proof.
  intros [a [v [capture result]]]. exists a, v. split; [exact capture|].
  destruct kind; simpl in result.
  - destruct result as [_ [_ [_ eventEq]]]. exact (proj2 eventEq).
  - destruct result as [_ [_ eventEq]]. exact eventEq.
Qed.
