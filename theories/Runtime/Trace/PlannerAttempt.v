From Stdlib Require Import List FMapPositive Lia.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Access.
Require Import Cyclith.Check.Core.CoreWF.
From Cyclith.Activation.Exec Require Import SzBits Value HMap Operands Operators.
From Cyclith.Activation.Spec Require Import Operands Control Operators.
From Cyclith.Activation.Masked Require Import Storage StorageLaws Eval Control Statement.
From Cyclith.Activation.Proofs Require Import Operands.
Require Import Cyclith.Runtime.Trace.SelectorConstancy.
Require Import Cyclith.Runtime.Trace.ContextFrame.
Require Import Cyclith.Runtime.Trace.ContextCoverage.
Require Import Cyclith.Runtime.Trace.ForContextAlignment.
Require Import Cyclith.Runtime.Trace.StatementView.
Import ListNotations.

Lemma choice_entry_mono (P Q : Site -> PartialEnv -> Prop)
    (E F : Stmt -> PartialEnv -> Prop) cs pe :
  (forall site actual, P site actual -> Q site actual) ->
  (forall stmt actual, E stmt actual -> F stmt actual) ->
  MaskedChoiceEntry P E cs pe -> MaskedChoiceEntry Q F cs pe.
Proof.
  intros Sites Children [Arms Default]. split.
  - eapply Forall_impl; [|exact Arms]. intros [test stmt] [Tests Child].
    split; [intros site I; apply Sites, Tests, I|apply Children, Child].
  - destruct (snd cs); auto.
Qed.

Theorem statement_entry_mono d owner (P Q : Site -> PartialEnv -> Prop) h stmt pe :
  (forall site actual, P site actual -> Q site actual) ->
  MaskedStatementEntry d owner P h stmt pe -> MaskedStatementEntry d owner Q h stmt pe.
Proof.
  intros Mono. revert stmt pe. induction h as [|h IH]; intros stmt pe [WF Entry].
  - split; assumption.
  - split; [exact WF|].
    destruct stmt; cbn [MaskedStatementEntry] in Entry |- *; try exact Entry.
    + intros s tail current Prefix. apply IH. eapply Entry; exact Prefix.
    + intros site I. apply Mono, Entry, I.
    + intros site I. apply Mono, Entry, I.
    + intros site I. apply Mono, Entry, I.
    + eapply choice_entry_mono; eauto.
    + destruct Entry as [Test Choices]. split; [apply Mono, Test|].
      eapply choice_entry_mono; eauto.
    + destruct Entry as [Init Loop]. split.
      * intros s tail current Prefix. apply IH. eapply Init; exact Prefix.
      * intros mid bs ns Run j current Prefix.
        destruct (Loop mid bs ns Run j current Prefix) as [Test Body]. split.
        -- intros site I. apply Mono, Test, I.
        -- intros start T. destruct (Body start T) as [B Steps]. split; [apply IH, B|].
           intros after bs' ns' R s tail actual A. apply IH. eapply Steps; eauto.
    + intros j current Prefix. destruct (Entry j current Prefix) as [Test Body].
      split; [exact Test|]. intros start T. apply IH, Body, T.
    + destruct Entry as [Test Loop]. split; [apply Mono, Test|].
      intros v repetitions V C j current Prefix.
      destruct (Loop v repetitions V C j current Prefix) as [T B].
      split; [exact T|]. intros start Hit. apply IH, B, Hit.
    + intros site I. apply Mono, Entry, I.
Qed.

Lemma attempt_context_run d owner symbols context h stmt (env after : PartialEnv) bs ns :
  ContextAvoids symbols context -> incl (mutatedSymbols stmt) symbols ->
  PartialContextExtends context env ->
  runStmtPartial d owner h stmt env = Done (PFellThrough after, (bs, ns)) ->
  PartialContextExtends context after.
Proof.
  intros Avoid Sub Ext Run key value Known.
  destruct (run_stmt_partial_frame d owner h stmt env after bs ns (slotSymbol key) Run
    ltac:(intro I; apply (Avoid key value Known), Sub, I) key eq_refl) as [FL FM].
  rewrite FL, FM. apply Ext, Known.
Qed.

Lemma attempt_context_seq d owner symbols context h xs (env after : PartialEnv) bs ns :
  ContextAvoids symbols context -> incl (mutatedSeq xs) symbols ->
  PartialContextExtends context env ->
  runSeq (runStmtPartial d owner h) xs env = Done (PFellThrough after, (bs, ns)) ->
  PartialContextExtends context after.
Proof.
  intros Avoid. revert env after bs ns. induction xs as [|head tail IH];
    intros env after bs ns Sub Ext Run; cbn [runSeq skip] in Run.
  - inversion Run; subst; exact Ext.
  - destruct (alignment_followed_fallthrough _ _ _ _ _ _ Run)
      as [mid [bs1 [ns1 [bs2 [ns2 [Head Tail]]]]]].
    eapply IH; [| |exact Tail].
    + intros i I. apply Sub, in_or_app. now right.
    + eapply attempt_context_run; [exact Avoid| |exact Ext|exact Head].
      intros i I. apply Sub, in_or_app. now left.
Qed.

Lemma attempt_context_seq_prefix d owner symbols context h xs (env : PartialEnv) rest actual :
  ContextAvoids symbols context -> incl (mutatedSeq xs) symbols ->
  PartialContextExtends context env ->
  MaskedSeqPrefix (runStmtPartial d owner h) xs env rest actual ->
  incl (seqSites rest) (seqSites xs) /\ incl (mutatedSeq rest) symbols /\
  PartialContextExtends context actual.
Proof.
  intros Avoid Sub Ext Prefix. revert Sub Ext. induction Prefix; intros Sub Ext.
  - split; [intros x I; exact I|]. split; assumption.
  - destruct (IHPrefix Sub Ext) as [Sites [Mut Current]]. split; [|split].
    + intros site I. apply Sites, in_or_app. now right.
    + intros i I. apply Mut, in_or_app. now right.
    + eapply attempt_context_run; [exact Avoid| |exact Current|exact H].
      intros i I. apply Mut, in_or_app. now left.
Qed.

Lemma attempt_context_loop test body context (env : PartialEnv) j actual :
  PartialContextExtends context env ->
  (forall k current start, PartialContextExtends context current ->
    test k current = Done (Some start) -> PartialContextExtends context start) ->
  (forall start after bs ns, PartialContextExtends context start ->
    body start = Done (PFellThrough after, (bs, ns)) -> PartialContextExtends context after) ->
  MaskedLoopPrefix test body 0%N env j actual -> PartialContextExtends context actual.
Proof.
  intros Ext Test Body Prefix. revert Ext. induction Prefix; intro Ext.
  - exact Ext.
  - eapply Body; [eapply Test; [apply IHPrefix; exact Ext|exact H]|exact H0].
Qed.

Lemma attempt_context_for_test d owner h stop j (env : PartialEnv) start :
  forTest d owner (statementBody (runStmtPartial d owner h)) stop j env = Done (Some start) ->
  start = env.
Proof.
  destruct stop as [x|]; cbn [forTest]; [|intros [= ->]; reflexivity].
  intros R. apply next_done in R. destruct R as [v [_ R]].
  apply next_done in R. destruct R as [bits [_ R]].
  destruct (nonzero bits); inversion R; reflexivity.
Qed.

Lemma attempt_context_each_test d symbols context dims j (env : PartialEnv) start :
  ContextAvoids symbols context -> incl (iteratorSymbols dims) symbols ->
  PartialContextExtends context env -> eachTest d dims j env = Done (Some start) ->
  PartialContextExtends context start.
Proof.
  intros Avoid Sub Ext Test. unfold eachTest in Test.
  destruct (N.ltb j (visits dims)); [|discriminate].
  apply next_done in Test. destruct Test as [v [Visit R]].
  apply require_done in Visit. inversion R; subst v.
  intros key value Known.
  destruct (visit_partial_frame d dims j env start (slotSymbol key) Visit
    ltac:(intro I; apply (Avoid key value Known), Sub, I) key eq_refl) as [FL FM].
  rewrite FL, FM. apply Ext, Known.
Qed.

Lemma attempt_context_repeat_test count j (env : PartialEnv) start :
  repeatTest count j env = Done (Some start) -> start = env.
Proof. unfold repeatTest. destruct (N.ltb j count); intros R; inversion R; reflexivity. Qed.

Lemma attempt_choice_entry d owner allowed symbols context h cs (env : PartialEnv) :
  ChoiceReady d owner allowed cs ->
  (forall i, ~ In i symbols -> ChoicesFrame i cs) ->
  (forall stmt, StatementReady d owner allowed stmt ->
    incl (mutatedSymbols stmt) symbols -> MaskedStatementEntry d owner
      (fun site actual => In site allowed /\ PartialContextExtends context actual) h stmt env) ->
  PartialContextExtends context env ->
  MaskedChoiceEntry (fun site actual => In site allowed /\ PartialContextExtends context actual)
    (MaskedStatementEntry d owner (fun site actual => In site allowed /\ PartialContextExtends context actual) h) cs env.
Proof.
  intros [Ready Default] Frame Child Ext. split.
  - apply Forall_forall. intros [test stmt] Member.
    apply Forall_forall with (x := (test, stmt)) in Ready; [|exact Member].
    destruct Ready as [Tests Stmt]. split.
    + intros site I. split; [apply Tests, I|exact Ext].
    + apply Child; [exact Stmt|]. intros i I.
      destruct (in_dec symbol_id_eq_dec i symbols); [assumption|].
      exfalso. exact (proj1 (Frame i n) test stmt Member I).
  - destruct (snd cs) as [stmt|] eqn:D; [|exact I].
    apply Child; [exact Default|]. intros i I.
    destruct (in_dec symbol_id_eq_dec i symbols); [assumption|].
    exfalso. exact (proj2 (Frame i n) stmt D I).
Qed.

Theorem statement_entry_invariant d owner h allowed symbols context stmt (env : PartialEnv) :
  (exists k, WFStmt d (InstanceOwner owner) k stmt) ->
  incl (sites stmt) allowed -> incl (mutatedSymbols stmt) symbols ->
  ContextAvoids symbols context -> PartialContextExtends context env ->
  MaskedStatementEntry d owner
    (fun site actual => In site allowed /\ PartialContextExtends context actual) h stmt env.
Proof.
  revert stmt env. induction h as [|h IH]; intros stmt env WF Sites Mut Avoid Ext.
  - split; [exact WF|exact I].
  - split; [exact WF|]. destruct WF as [scope WF].
    assert (Seq : forall xs initial k mode,
      WFSeq d (InstanceOwner owner) k mode xs ->
      incl (seqSites xs) allowed -> incl (mutatedSeq xs) symbols ->
      PartialContextExtends context initial ->
      MaskedSeqEntry (runStmtPartial d owner h)
        (MaskedStatementEntry d owner
          (fun site actual => In site allowed /\ PartialContextExtends context actual) h) xs initial).
    { intros xs initial k mode W S M E child tail actual Prefix.
      destruct (attempt_context_seq_prefix d owner symbols context h xs initial
        (SCons child tail) actual Avoid M E Prefix) as [SS [MM EE]].
      assert (WW : WFSeq d (InstanceOwner owner) k mode (SCons child tail)).
      { clear -W Prefix. induction Prefix; auto. cbn [WFSeq] in IHPrefix. tauto. }
      apply IH.
      - exists k. cbn [WFSeq] in WW. tauto.
      - intros site I. apply S, SS, in_or_app. now left.
      - intros i I. apply MM, in_or_app. now left.
      - exact Avoid.
      - exact EE. }
    destruct stmt as [a|a j name xs|a i init|a|a l op form cv|a q x yes no|
      a mode q x arms|a j init stop steps body|a j x dims body|a x body|a value];
      cbn [MaskedStatementEntry]; cbn [WFStmt] in WF.
    + exact I.
    + eapply Seq; [exact (proj2 WF)|exact Sites|exact Mut|exact Ext].
    + intros site I. split; [apply Sites, I|].
      intros key value Known.
      assert (NE : slotSymbol key <> i).
      { intro Eq. apply (Avoid key value Known), Mut. cbn [mutatedSymbols]. left. exact (eq_sym Eq). }
      destruct (forget_partial_frame env i key NE) as [FL FM].
      rewrite FL, FM. exact (Ext key value Known).
    + intros site I. split; [apply Sites, I|exact Ext].
    + intros site I. split; [apply Sites, I|exact Ext].
    + eapply attempt_choice_entry.
      * eapply ready_branches; [exact (proj1 (proj2 WF))|exact (proj2 (proj2 WF))|exact Sites].
      * intros i N. apply branches_frame. intro I. apply N, Mut, I.
      * intros child [W S] M. apply IH; assumption.
      * exact Ext.
    + split; [split; [apply Sites; now left|exact Ext]|].
      eapply attempt_choice_entry.
      * eapply ready_cases; [exact (proj2 WF)|]. intros site I. apply Sites. now right.
      * intros i N. apply cases_frame. intro I. apply N, Mut, I.
      * intros child [W S] M. apply IH; assumption.
      * exact Ext.
    + destruct WF as [J [Init [Stop [Steps Body]]]]. split.
      * eapply Seq; [exact Init| | |exact Ext].
        -- intros site I. apply Sites, in_or_app. now left.
        -- intros i I. apply Mut, in_or_app. now left.
      * intros mid bs ns InitRun j0 current Prefix.
        assert (Mid : PartialContextExtends context mid).
        { eapply attempt_context_seq; [exact Avoid| |exact Ext|exact InitRun].
          intros i I. apply Mut, in_or_app. now left. }
        assert (Current : PartialContextExtends context current).
        { eapply attempt_context_loop; [exact Mid| | |exact Prefix].
          - intros k e start E T. apply attempt_context_for_test in T. now subst.
          - intros start after bs' ns' E Run.
            destruct (alignment_followed_fallthrough _ _ _ _ _ _ Run)
              as [bodyEnd [bs1 [ns1 [bs2 [ns2 [BR SR]]]]]].
            eapply attempt_context_seq; [exact Avoid| | |exact SR].
            + intros i I. apply Mut, in_or_app. right. apply in_or_app. now left.
            + eapply attempt_context_run; [exact Avoid| |exact E|exact BR].
              intros i I. apply Mut, in_or_app. right. apply in_or_app. now right. }
        split.
        -- intros site I. split; [|exact Current]. apply Sites, in_or_app.
           right. apply in_or_app. now left.
        -- intros start Test. apply attempt_context_for_test in Test. subst start. split.
           ++ apply IH; [now exists j| | |exact Avoid|exact Current].
              ** intros site I. apply Sites, in_or_app. right. apply in_or_app.
                 right. apply in_or_app. now right.
              ** intros i I. apply Mut, in_or_app. right. apply in_or_app. now right.
           ++ intros after bs' ns' Run. eapply Seq; [exact Steps| | |].
              ** intros site I. apply Sites, in_or_app. right. apply in_or_app.
                 right. apply in_or_app. now left.
              ** intros i I. apply Mut, in_or_app. right. apply in_or_app. now left.
              ** eapply attempt_context_run; [exact Avoid| |exact Current|exact Run].
                 intros i I. apply Mut, in_or_app. right. apply in_or_app. now right.
    + intros j0 current Prefix.
      assert (Each : forall k e start, PartialContextExtends context e ->
        eachTest d dims k e = Done (Some start) -> PartialContextExtends context start).
      { intros k e start E T. eapply attempt_context_each_test; [exact Avoid| |exact E|exact T].
        intros i I. apply Mut, in_or_app. now left. }
      assert (Body : forall e after bs ns, PartialContextExtends context e ->
        runStmtPartial d owner h body e = Done (PFellThrough after, (bs, ns)) ->
        PartialContextExtends context after).
      { intros e after bs ns E R. eapply attempt_context_run; [exact Avoid| |exact E|exact R].
        intros i I. apply Mut, in_or_app. now right. }
      split; [exact I|]. intros start Test. apply IH.
      * exists j. tauto.
      * intros site I. apply Sites. now right.
      * intros i I. apply Mut, in_or_app. now right.
      * exact Avoid.
      * eapply Each; [|exact Test]. eapply attempt_context_loop; eauto.
    + split; [split; [apply Sites; now left|exact Ext]|].
      intros v count Expr Count j0 current Prefix. split; [exact I|].
      intros start Test. apply attempt_context_repeat_test in Test. subst start.
      apply IH; [now exists scope| |exact Mut|exact Avoid|].
      * intros site I. apply Sites. now right.
      * eapply attempt_context_loop; [exact Ext| | |exact Prefix].
        -- intros k e start E T. apply attempt_context_repeat_test in T. now subst.
        -- intros e after bs ns E R.
           eapply (attempt_context_run d owner symbols context h body);
             [exact Avoid|exact Mut|exact E|exact R].
    + intros site I. split; [apply Sites, I|exact Ext].
Qed.

Theorem statement_entry_fallback d owner scope h stmt context (env : PartialEnv) :
  WFStmt d (InstanceOwner owner) scope stmt -> PartialContextExtends context env ->
  MaskedStatementEntry d owner
    (fun site actual => In site (sites stmt) /\
      PartialContextExtends (stableContext context stmt) actual) h stmt env.
Proof.
  intros W E. apply statement_entry_invariant with (symbols := mutatedSymbols stmt).
  - now exists scope.
  - intros site I. exact I.
  - intros i I. exact I.
  - apply alignment_stable_avoids.
  - eapply partial_context_extends_trans_env; [apply forget_symbols_weakens|exact E].
Qed.
