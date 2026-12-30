Require Import Cyclith.Check.Access.
Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.Value
  Cyclith.Activation.Exec.HMap
  Cyclith.Activation.Exec.Operands
  Cyclith.Activation.Exec.Operators
  Cyclith.Activation.Exec.Region
  Cyclith.Activation.Exec.Prepare
  Cyclith.Activation.Exec.Invoke.
Require Import Cyclith.Activation.Spec.Control
  Cyclith.Activation.Spec.Operands
  Cyclith.Activation.Spec.Operators.
Require Import Cyclith.Activation.Masked.Storage
  Cyclith.Activation.Masked.Eval
  Cyclith.Activation.Masked.Statement.
Import ListNotations.

(* Pure syntactic site predicates for planner entry proofs. *)
Definition StatementSites allowed s := incl (sites s) allowed.
Definition StatementReady d owner allowed s :=
  (exists k, WFStmt d (InstanceOwner owner) k s) /\ StatementSites allowed s.

Definition TestSites t := match t with
  | Guard x => [Observe x]
  | Labels ls => flat_map (fun l => match l with ValueLabel x => [Observe x] | _ => [] end) (items ls) end.

Definition ChoiceReady d owner allowed (cs : Choices) :=
  Forall (fun ts => incl (TestSites (fst ts)) allowed /\ StatementReady d owner allowed (snd ts)) (fst cs) /\
  match snd cs with None => True | Some s => StatementReady d owner allowed s end.

Lemma ready_alternatives d owner allowed s :
  StatementReady d owner allowed s -> ChoiceReady d owner allowed (alternatives s).
Proof.
  revert s. fix IH 1. intros s Ready.
  destruct s as [a|a j name xs|a i init|a|a l op form cv|a q x yes no|
    a mode q x arms|a j init stop steps body|a j x dims body|a x body|a x];
    try solve [split; [constructor|exact Ready]].
  destruct q; try solve [split; [constructor|exact Ready]].
  destruct Ready as [[k [X [Y N]]] S].
  assert (YS : StatementReady d owner allowed yes).
  { split; [now exists k|]. intros t T. apply S. cbn [sites]. right. apply in_or_app. now left. }
  assert (XS : incl [Observe x] allowed).
  { intros t [<-|[]]. apply S. now left. }
  destruct no as [z|].
  - assert (ZS : StatementReady d owner allowed z).
    { split; [now exists k|]. intros t T. apply S. right. apply in_or_app. now right. }
    destruct (IH z ZS) as [A B]. split; [constructor; [split; assumption|exact A]|exact B].
  - split; [constructor; [split; assumption|constructor]|exact I].
Qed.

Lemma ready_branches d owner allowed k x yes no :
  WFStmt d (InstanceOwner owner) k yes ->
  (match no with None => True | Some z => WFStmt d (InstanceOwner owner) k z end) ->
  incl (Observe x :: (sites yes ++ match no with None => [] | Some z => sites z end)) allowed ->
  ChoiceReady d owner allowed (branches x yes no).
Proof.
  intros Y N S. assert (YS : StatementReady d owner allowed yes).
  { split; [now exists k|]. intros t T. apply S. right. apply in_or_app. now left. }
  assert (XS : incl [Observe x] allowed) by (intros t [<-|[]]; apply S; now left).
  destruct no as [z|]; [|split; [constructor; [split; assumption|constructor]|exact I]].
  assert (ZS : StatementReady d owner allowed z).
  { split; [now exists k|]. intros t T. apply S. right. apply in_or_app. now right. }
  destruct (ready_alternatives d owner allowed z ZS) as [A B].
  split; [constructor; [split; assumption|exact A]|exact B].
Qed.

Lemma ready_cases d owner allowed k arms :
  WFArms d (InstanceOwner owner) k arms -> incl (armSites arms) allowed ->
  ChoiceReady d owner allowed (cases arms).
Proof.
  induction arms as [|a ls s tail IH|a s tail IH]; cbn [WFArms armSites cases]; intros W S.
  - split; [constructor|exact I].
  - destruct W as [W T].
    assert (SS : StatementReady d owner allowed s).
    { split; [now exists k|]. intros t U. apply S,in_or_app. right. apply in_or_app. now left. }
    destruct (IH T ltac:(intros t U; apply S,in_or_app; right; apply in_or_app; now right)) as [A B].
    split; [constructor; [split; [|exact SS]|exact A]|exact B].
    intros t U. apply S,in_or_app. now left.
  - destruct W as [W T].
    destruct (IH T ltac:(intros t U; apply S,in_or_app; now right)) as [A B].
    split; [exact A|]. split; [now exists k|]. intros t U. apply S,in_or_app. now left.
Qed.

(* Masked execution-prefix relations and statement-entry predicate directly
   over Masked.Statement.{runStmtPartial,runSeq,iterate,forTest,eachTest,repeatTest}. *)
Inductive MaskedSeqPrefix (step : Executor) :
    StmtSeq -> PartialEnv -> StmtSeq -> PartialEnv -> Prop :=
| masked_seq_prefix_here xs pe : MaskedSeqPrefix step xs pe xs pe
| masked_seq_prefix_step xs pe s tail current after bs ns :
    MaskedSeqPrefix step xs pe (SCons s tail) current ->
    step s current = Done (PFellThrough after,(bs,ns)) ->
    MaskedSeqPrefix step xs pe tail after.

Inductive MaskedLoopPrefix (test : Probe) (body : Command) :
    N -> PartialEnv -> N -> PartialEnv -> Prop :=
| masked_loop_prefix_here j pe : MaskedLoopPrefix test body j pe j pe
| masked_loop_prefix_step j pe k current start after bs ns :
    MaskedLoopPrefix test body j pe k current ->
    test k current = Done (Some start) ->
    body start = Done (PFellThrough after,(bs,ns)) ->
    MaskedLoopPrefix test body j pe (N.succ k) after.

Definition MaskedSeqEntry (step : Executor) (E : Stmt -> PartialEnv -> Prop) xs initial :=
  forall s tail current,
    MaskedSeqPrefix step xs initial (SCons s tail) current -> E s current.

Definition MaskedLoopEntry (test : Probe) (body : Command)
    (T : N -> PartialEnv -> Prop) (B : PartialEnv -> Prop) initial :=
  forall j current, MaskedLoopPrefix test body 0%N initial j current ->
    T j current /\ (forall start, test j current = Done (Some start) -> B start).

Definition MaskedChoiceEntry (P : Site -> PartialEnv -> Prop) (E : Stmt -> PartialEnv -> Prop)
    (cs : Choices) pe :=
  Forall (fun ts => (forall site, In site (TestSites (fst ts)) -> P site pe) /\ E (snd ts) pe) (fst cs) /\
  match snd cs with None => True | Some s => E s pe end.

Fixpoint MaskedStatementEntry d owner (P : Site -> PartialEnv -> Prop) h s pe : Prop :=
  (exists k, WFStmt d (InstanceOwner owner) k s) /\
  match h with
  | O => True
  | S n =>
    let sub := runStmtPartial d owner n in
    let run := statementBody sub in
    let E := MaskedStatementEntry d owner P n in
    match s with
    | SNull _ => True
    | SBlock _ _ _ xs => MaskedSeqEntry sub E xs pe
    | SDeclare _ i init => forall site, In site (optSite init) -> P site (forgetPartial pe i)
    | SAssign _ | SIncDec _ _ _ _ _ => forall site, In site (sites s) -> P site pe
    | SIf _ q x yes no => MaskedChoiceEntry P E (branches x yes no) pe
    | SCase _ mode q x arms => P (Observe x) pe /\ MaskedChoiceEntry P E (cases arms) pe
    | SFor _ _ init stop steps body =>
        MaskedSeqEntry sub E init pe /\
        forall mid bs ns, runSeq sub init pe = Done (PFellThrough mid,(bs,ns)) ->
          MaskedLoopEntry (forTest d owner run stop) (followedBy (sub body) (runSeq sub steps))
            (fun _ current => forall site, In site (optSite stop) -> P site current)
            (fun start => E body start /\ forall after bs' ns',
              sub body start = Done (PFellThrough after,(bs',ns')) -> MaskedSeqEntry sub E steps after) mid
    | SForeach _ _ _ dims body =>
        MaskedLoopEntry (eachTest d dims) (sub body) (fun _ _ => True) (E body) pe
    | SRepeat _ x body => P (Observe x) pe /\
        forall v count, evalDemand d owner run pe x = Done v -> asIndex d (exprType x) v = Done count ->
          MaskedLoopEntry (repeatTest (Z.to_N count)) (sub body) (fun _ _ => True) (E body) pe
    | SReturn _ value => forall site, In site (optSite value) -> P site pe
    end
  end.
