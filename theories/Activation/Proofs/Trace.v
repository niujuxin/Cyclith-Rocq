From Stdlib Require Import FMapPositive.
Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Spec.Eval.
Require Import Cyclith.Activation.Spec.Operands.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.IR.Stmt.
Require Import Cyclith.IR.Expr.
Import ListNotations.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap Cyclith.Activation.Exec.Operands Cyclith.Activation.Exec.Operators Cyclith.Activation.Exec.Eval Cyclith.Activation.Exec.Address Cyclith.Activation.Exec.Deposit Cyclith.Activation.Exec.Assignment Cyclith.Activation.Exec.Control Cyclith.Activation.Exec.Statement.
Require Import Cyclith.Activation.Spec.Statement Cyclith.Activation.Spec.Trace Cyclith.Activation.Spec.Claims.
Require Import Cyclith.Activation.Proofs.Statement.

(* General trace projection to the existing issue relation. *)
Theorem traced_issues_projection : forall d owner body e s kind out ws events,
  TracedIssues d owner body e s kind out ws events ->
  Issues d owner body e s kind out ws.
Proof. intros; eapply traced_issues_projects; eauto. Qed.

Lemma traced_issues_exact d owner body e s kind out ws :
  (exists events, TracedIssues d owner body e s kind out ws events) <->
  Issues d owner body e s kind out ws.
Proof.
  split; [intros [events H]; eapply traced_issues_projects; exact H|].
  intros [a [v [C H]]].
  exists [(match kind with Blocking => EventBlocking | Nonblocking => EventNonblocking end,a,v)].
  exists a,v. split; [exact C|]. destruct kind; cbn in *.
  - destruct H as [after [S [O W]]]. exists after. auto.
  - tauto.
Qed.

Definition TraceProjects (traced : TracedAction) (plain : Action) :=
  forall e out ws, (exists events, traced e out ws events) <-> plain e out ws.

Lemma traced_skip_exact : TraceProjects TracedSkip Skip.
Proof. intros e out ws. unfold TracedSkip. split; [firstorder|intro H; exists []; auto]. Qed.

Lemma traced_then_exact a b x y :
  TraceProjects a x -> TraceProjects b y ->
  TraceProjects (TracedThen a b) (Then x y).
Proof.
  intros A B e out ws. unfold TracedThen,Then. split.
  - intros [events [first [prefix [before [F T]]]]].
    exists first,prefix. split; [apply A; eauto|].
    destruct first; [tauto|]. destruct T as [rest [after [R [W E]]]].
    exists rest. split; [apply B; eauto|exact W].
  - intros [first [prefix [F T]]]. apply A in F.
    destruct F as [before F]. destruct first.
    + exists before, (Returned v), prefix, before. tauto.
    + destruct T as [rest [R W]]. apply B in R. destruct R as [after R].
      exists (before ++ after), (FellThrough e0), prefix, before.
      split; [exact F|]. exists rest,after. auto.
Qed.

Lemma traced_seq_exact step plain :
  (forall s, TraceProjects (step s) (plain s)) -> forall xs,
  TraceProjects (TracedExecutesSeq step xs) (ExecutesSeq plain xs).
Proof.
  intros H xs. induction xs; cbn [TracedExecutesSeq ExecutesSeq];
    [apply traced_skip_exact|apply traced_then_exact; auto].
Qed.

Lemma traced_iterates_exact test a x : TraceProjects a x -> forall n j,
  TraceProjects (TracedIterates test a n j) (Iterates test x n j).
Proof.
  intros A n. induction n as [|n IH]; intros j e out ws;
    cbn [TracedIterates Iterates]; split.
  all: try (intros [events [next [T H]]]; exists next; split; [exact T|];
    destruct next; [contradiction|apply traced_skip_exact; eauto]).
  all: try (intros [next [T H]]; destruct next; [contradiction|];
    apply traced_skip_exact in H; destruct H as [events H];
    exists events,None; auto).
  - intros [events [next [T H]]]. exists next. split; [exact T|].
    destruct next; [eapply traced_then_exact; [exact A|apply IH|eauto]|
      apply traced_skip_exact; eauto].
  - intros [next [T H]]. destruct next.
    + apply (traced_then_exact _ _ _ _ A (IH (N.succ j))) in H.
      destruct H as [events H]. exists events,(Some e0). auto.
    + apply traced_skip_exact in H. destruct H as [events H]. exists events,None. auto.
Qed.

Lemma traced_branch_exact d owner body step plain :
  (forall s, TraceProjects (step s) (plain s)) -> forall sel q cs,
  TraceProjects (TracedBranch d owner body step sel q cs)
    (Branch d owner body plain sel q cs).
Proof.
  intros H sel q cs e out ws. unfold TracedBranch,Branch. split.
  - intros [events [selected [S T]]]. exists selected. split; [exact S|].
    destruct selected; [apply H; eauto|apply traced_skip_exact; eauto].
  - intros [selected [S T]]. destruct selected.
    + apply H in T. destruct T as [events T]. exists events,(Some s). auto.
    + apply traced_skip_exact in T. destruct T as [events T]. exists events,None. auto.
Qed.

Lemma traced_executes_exact d owner body step plain :
  (forall s, TraceProjects (step s) (plain s)) -> forall n s,
  TraceProjects (TracedExecutes d owner body step n s)
    (Executes d owner body plain n s).
Proof.
  intros H n s e out ws. destruct s;
    cbn [TracedExecutes Executes].
  - apply traced_skip_exact.
  - apply traced_seq_exact; exact H.
  - split.
    + intros [events [after [D S]]]. exists after. split; [exact D|].
      apply traced_skip_exact; eauto.
    + intros [after [D S]]. apply traced_skip_exact in S.
      destruct S as [events S]. exists events,after. auto.
  - split.
    + intros [events [R T]]. split; [exact R|]. apply traced_issues_exact; eauto.
    + intros [R T]. apply traced_issues_exact in T. destruct T as [events T].
      exists events. auto.
  - apply traced_issues_exact.
  - apply traced_branch_exact; exact H.
  - split.
    + intros [events [a [E B]]]. exists a. split; [exact E|].
      eapply traced_branch_exact; [exact H|eauto].
    + intros [a [E B]]. apply (traced_branch_exact _ _ _ _ _ H) in B.
      destruct B as [events B]. exists events,a. auto.
  - apply traced_then_exact; [apply traced_seq_exact; exact H|].
    apply traced_iterates_exact. apply traced_then_exact;
      [apply H|apply traced_seq_exact; exact H].
  - apply traced_iterates_exact, H.
  - split.
    + intros [events [a [p [E [P T]]]]]. exists a,p.
      repeat split; try assumption. eapply traced_iterates_exact; [apply H|eauto].
    + intros [a [p [E [P T]]]]. apply (traced_iterates_exact _ _ _ (H _) n 0%N) in T.
      destruct T as [events T]. exists events,a,p. auto.
  - match goal with |- context[match ?x with Some _ => _ | None => _ end] => destruct x end;
      [|firstorder]. split.
    + intros [events [v [E [O [W T]]]]]. exists v. auto.
    + intros [v [E [O W]]]. exists [],v. auto.
Qed.

Theorem traced_derives_exact d owner h s e out ws :
  (exists events, TracedDerives d owner h s e out ws events) <->
  Derives d owner h s e out ws.
Proof.
  revert s e out ws. induction h as [|n IH]; intros s e out ws.
  - cbn [TracedDerives Derives]. firstorder.
  - cbn [TracedDerives Derives]. apply traced_executes_exact. exact IH.
Qed.

Theorem traced_finite_execution_exact d owner s e out ws :
  (exists events, TracedFiniteExecution d owner s e out ws events) <->
  FiniteExecution d owner s e out ws.
Proof.
  split.
  - intros [events [h H]]. exists h. apply traced_derives_exact; eauto.
  - intros [h H]. apply traced_derives_exact in H. destruct H as [events H].
    exists events,h. exact H.
Qed.

Theorem traced_activation_exact d h p e out ws :
  activate d h p e = Done (out,ws) <->
  exists events, TracedActivation d h p e out ws events.
Proof. unfold activate,TracedActivation. rewrite traced_derives_exact. apply statement_exact. Qed.
