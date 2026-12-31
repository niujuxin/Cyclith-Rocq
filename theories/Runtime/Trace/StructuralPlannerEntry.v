From Stdlib Require Import List.
Require Import Cyclith.Check.Access.
Require Import Cyclith.Check.Core.CoreWF.
From Cyclith.Activation.Exec Require Import HMap Operands Value.
From Cyclith.Activation.Spec Require Import Operands Control.
From Cyclith.Activation.Masked Require Import Storage Statement.
Require Import Cyclith.Runtime.Trace.SelectorConstancy.
Require Import Cyclith.Runtime.Trace.ContextFrame.
Require Import Cyclith.Runtime.Trace.ContextHeader.
Require Import Cyclith.Runtime.Trace.ContextCoverage.
Require Import Cyclith.Runtime.Trace.ForContextAlignment.
Require Import Cyclith.Runtime.Trace.StatementView.
Require Import Cyclith.Runtime.Trace.PlannerAttempt.
Import ListNotations.

(* Definitionally the public joint-membership predicate, without importing the
   main mutual proof. Inclusion preserves the site and its contexts together. *)
Definition StructuralJoint (plan : list ContextSite) (site : Site) (actual : PartialEnv) :=
  exists contexts planned, In (site, contexts) plan /\
    In planned contexts /\ PartialContextExtends planned actual.

Lemma structural_joint_mono first second site actual :
  incl first second -> StructuralJoint first site actual ->
  StructuralJoint second site actual.
Proof.
  intros Sub [contexts [planned [Member Rest]]].
  exists contexts, planned. split; [apply Sub, Member|exact Rest].
Qed.

(* Entry to the current statement requires no result from that statement.
   Only preceding statements must have completed and fallen through. Thus a
   final Missing/Invalid/Unsafe/Exhausted attempt is included, whereas a return
   cannot be crossed. The relation is independent of contextual planning. *)
Inductive SeqAttempt (step : Executor) : StmtSeq -> PartialEnv -> Stmt -> PartialEnv -> Prop :=
| seq_attempt_head stmt tail env :
    SeqAttempt step (SCons stmt tail) env stmt env
| seq_attempt_tail head tail env mid bs ns stmt actual :
    step head env = Done (PFellThrough mid, (bs, ns)) ->
    SeqAttempt step tail mid stmt actual ->
    SeqAttempt step (SCons head tail) env stmt actual.

Lemma structural_prefix_attempt step xs initial rest current :
  MaskedSeqPrefix step xs initial rest current ->
  forall stmt actual, SeqAttempt step rest current stmt actual ->
    SeqAttempt step xs initial stmt actual.
Proof.
  intro Prefix. induction Prefix; intros stmt actual Attempt; [exact Attempt|].
  apply IHPrefix. eapply seq_attempt_tail; eauto.
Qed.

(* The tail callback is at lower planner fuel, but retains execution fuel h.
   Transfer is performed only along completed masked prefixes. *)
Theorem structural_sequence_positive d owner n remaining scope mode context xs (env : PartialEnv) h :
  WF d -> WFSeq d (InstanceOwner owner) scope mode xs ->
  PartialContextExtends context env ->
  (forall budget context stmt actual,
    WFStmt d (InstanceOwner owner) scope stmt -> PartialContextExtends context actual ->
    MaskedStatementEntry d owner
      (StructuralJoint (rawContextSites (footprintDesign d owner) n budget context stmt))
      h stmt actual) ->
  (forall budget context tail actual,
    WFSeq d (InstanceOwner owner) scope mode tail -> PartialContextExtends context actual ->
    MaskedSeqEntry (runStmtPartial d owner h)
      (MaskedStatementEntry d owner
        (StructuralJoint (contextSeqSites (footprintDesign d owner) n budget context tail)) h)
      tail actual) ->
  MaskedSeqEntry (runStmtPartial d owner h)
    (MaskedStatementEntry d owner
      (StructuralJoint (contextSeqSites (footprintDesign d owner)
        (S n) (S remaining) context xs)) h) xs env.
Proof.
  intros Design Well Ext Raw Tail stmt rest actual Prefix.
  assert (Attempt : SeqAttempt (runStmtPartial d owner h) xs env stmt actual).
  { eapply structural_prefix_attempt; [exact Prefix|constructor]. }
  destruct xs as [|head tail]; [inversion Attempt|].
  destruct (splitBudget remaining (loopCountStmt head) (loopCountSeq tail)) as [b1 b2] eqn:Split.
  inversion Attempt as [s t e|s t e mid bs ns target reached Run Later]; subst.
  - cbn [WFSeq] in Well. destruct Well as [_ [Head _]].
    eapply statement_entry_mono; [|exact (Raw b1 context stmt actual Head Ext)].
    intros site current J. eapply structural_joint_mono; [|exact J].
    intros pair Member. cbn [contextSeqSites]. rewrite Split. apply in_or_app. now left.
  - cbn [WFSeq] in Well. destruct Well as [_ [Head Rest]].
    set (next := match contextHeader (footprintDesign d owner) context head with
      | Some mid => mid | None => stableContext context head end).
    assert (Next : PartialContextExtends next mid).
    { unfold next. destruct (contextHeader (footprintDesign d owner) context head)
        as [planned|] eqn:Header.
      - eapply header_transfer; eauto.
      - eapply run_stmt_partial_frame_context; eauto. }
    (* The actual tail entry is selected by its own masked prefix. *)
    assert (TailEntry : MaskedStatementEntry d owner
      (StructuralJoint (contextSeqSites (footprintDesign d owner) n
        b2 next tail)) h stmt actual).
    { (* SeqAttempt and MaskedSeqPrefix describe the same completed prefix. *)
      assert (Convert : forall ys start s reached,
        SeqAttempt (runStmtPartial d owner h) ys start s reached ->
        exists suffix, MaskedSeqPrefix (runStmtPartial d owner h) ys start
          (SCons s suffix) reached).
      { intros ys start s reached A. induction A.
        - eexists. constructor.
        - destruct IHA as [suffix P]. exists suffix.
          assert (Compose : forall ys e rest current,
            MaskedSeqPrefix (runStmtPartial d owner h) ys e rest current ->
            forall whole initial,
            MaskedSeqPrefix (runStmtPartial d owner h) whole initial ys e ->
            MaskedSeqPrefix (runStmtPartial d owner h) whole initial rest current).
          { intros ys e remainingSeq curr Pr. induction Pr; intros whole initial Begin.
            - exact Begin.
            - eapply masked_seq_prefix_step; [apply IHPr; exact Begin|eassumption]. }
          eapply Compose; [exact P|].
          eapply masked_seq_prefix_step; [constructor|eassumption]. }
      destruct (Convert _ _ _ _ Later) as [suffix P].
      eapply Tail; eauto. }
    eapply statement_entry_mono; [|exact TailEntry].
    intros site current J. eapply structural_joint_mono; [|exact J].
    intros pair Member. cbn [contextSeqSites]. rewrite Split. apply in_or_app. now right.
Qed.

(* Arm recursion does not execute the earlier arm bodies. Thus its environment
   is unchanged, including when a later default overrides an earlier one. *)
Theorem structural_arms_positive d owner n remaining scope context arms (env : PartialEnv) h :
  WFArms d (InstanceOwner owner) scope arms -> PartialContextExtends context env ->
  (forall budget stmt, WFStmt d (InstanceOwner owner) scope stmt ->
    MaskedStatementEntry d owner
      (StructuralJoint (rawContextSites (footprintDesign d owner) n
        budget context stmt)) h stmt env) ->
  (forall budget tail, WFArms d (InstanceOwner owner) scope tail ->
    MaskedChoiceEntry
      (StructuralJoint (contextArmSites (footprintDesign d owner) n
        budget context tail))
      (MaskedStatementEntry d owner
        (StructuralJoint (contextArmSites (footprintDesign d owner) n
          budget context tail)) h) (cases tail) env) ->
  MaskedChoiceEntry
    (StructuralJoint (contextArmSites (footprintDesign d owner)
      (S n) (S remaining) context arms))
    (MaskedStatementEntry d owner
      (StructuralJoint (contextArmSites (footprintDesign d owner)
        (S n) (S remaining) context arms)) h) (cases arms) env.
Proof.
  intros Well Ext Raw Tail.
  destruct arms as [|a labels stmt tail|a stmt tail].
  - split; [constructor|exact I].
  - cbn [WFArms] in Well. destruct Well as [Head Rest].
    destruct (splitBudget remaining (loopCountStmt stmt) (loopCountArms tail)) as [b1 b2] eqn:Split.
    specialize (Tail b2 tail Rest). destruct Tail as [Tests Default].
    cbn [cases prependTest fst snd]. split.
    + constructor.
      * split.
        -- intros site Member. exists [context], context. split.
           ++ cbn [contextArmSites]. rewrite Split. apply in_or_app. left.
              apply in_map_iff. exists site. split; [reflexivity|exact Member].
           ++ split; [now left|exact Ext].
        -- eapply statement_entry_mono; [|exact (Raw b1 stmt Head)].
           intros site actual J. eapply structural_joint_mono; [|exact J].
           intros pair Member. cbn [contextArmSites]. rewrite Split. apply in_or_app. right.
           apply in_or_app. now left.
      * eapply Forall_impl; [|exact Tests]. intros [test body] [T B]. split.
        -- intros site Member. eapply structural_joint_mono; [|apply T, Member].
           intros pair M. cbn [contextArmSites]. rewrite Split. apply in_or_app. right.
           apply in_or_app. now right.
        -- eapply statement_entry_mono; [|exact B].
           intros site actual J. eapply structural_joint_mono; [|exact J].
           intros pair M. cbn [contextArmSites]. rewrite Split. apply in_or_app. right.
           apply in_or_app. now right.
    + cbn [prependTest snd]. destruct (snd (cases tail)); [|exact I].
      eapply statement_entry_mono; [|exact Default].
      intros site actual J. eapply structural_joint_mono; [|exact J].
      intros pair M. cbn [contextArmSites]. rewrite Split. apply in_or_app. right.
      apply in_or_app. now right.
  - cbn [WFArms] in Well. destruct Well as [Head Rest].
    destruct (splitBudget remaining (loopCountStmt stmt) (loopCountArms tail)) as [b1 b2] eqn:Split.
    destruct (Tail b2 tail Rest) as [Tests Default].
    cbn [cases fst snd]. split.
    + eapply Forall_impl; [|exact Tests]. intros [test body] [T B]. split.
      * intros site Member. eapply structural_joint_mono; [|apply T, Member].
        intros pair M. cbn [contextArmSites]. rewrite Split. apply in_or_app. now right.
      * eapply statement_entry_mono; [|exact B].
        intros site actual J. eapply structural_joint_mono; [|exact J].
        intros pair M. cbn [contextArmSites]. rewrite Split. apply in_or_app. now right.
    + eapply statement_entry_mono; [|exact (Raw b1 stmt Head)].
      intros site actual J. eapply structural_joint_mono; [|exact J].
      intros pair M. cbn [contextArmSites]. rewrite Split. apply in_or_app. now left.
Qed.

(* Only unqualified else-if is flattened by [alternatives]. One extra masked
   height exposes its choice entry; the fallback payload uses height h. *)
Lemma structural_alternatives_entry d owner P h stmt env :
  (forall height, MaskedStatementEntry d owner P height stmt env) ->
  MaskedChoiceEntry P (MaskedStatementEntry d owner P h) (alternatives stmt) env.
Proof.
  intro Entries. destruct stmt; try (split; [constructor|apply Entries]).
  destruct qualifier; try (split; [constructor|apply Entries]).
  exact (proj2 (Entries (S h))).
Qed.

Theorem structural_if_positive d owner scope context (env : PartialEnv) n remaining h
    ann q x yes no :
  WFStmt d (InstanceOwner owner) scope (SIf ann q x yes no) ->
  PartialContextExtends context env ->
  (forall budget childContext actual stmt childScope height,
    WFStmt d (InstanceOwner owner) childScope stmt ->
    PartialContextExtends childContext actual ->
    MaskedStatementEntry d owner
      (StructuralJoint (rawContextSites (footprintDesign d owner)
        n budget childContext stmt)) height stmt actual) ->
  MaskedStatementEntry d owner
    (StructuralJoint (rawContextSites (footprintDesign d owner)
      (S n) (S remaining) context (SIf ann q x yes no)))
    (S h) (SIf ann q x yes no) env.
Proof.
  intros Well Ext Raw.
  set (safe := stableContext context (SIf ann q x yes no)).
  assert (Safe : PartialContextExtends safe env).
  { eapply partial_context_extends_trans_env; [apply forget_symbols_weakens|exact Ext]. }
  split; [exists scope; exact Well|].
  cbn [WFStmt] in Well. destruct Well as [Cond [Yes No]].
  cbn [MaskedStatementEntry branches MaskedChoiceEntry prependTest fst snd].
  destruct (splitBudget remaining (loopCountStmt yes)
    (match no with Some z => loopCountStmt z | None => 0 end)) as [b1 b2] eqn:Split.
  assert (Y : MaskedStatementEntry d owner
    (StructuralJoint (rawContextSites (footprintDesign d owner)
      (S n) (S remaining) context (SIf ann q x yes no))) h yes env).
  { eapply statement_entry_mono; [|exact (Raw b1 safe env
      yes scope h Yes Safe)].
    intros site actual J. eapply structural_joint_mono; [|exact J].
    intros pair Member. cbn [rawContextSites]. rewrite Split. right. apply in_or_app. now left. }
  assert (N : MaskedChoiceEntry
    (StructuralJoint (rawContextSites (footprintDesign d owner)
      (S n) (S remaining) context (SIf ann q x yes no)))
    (MaskedStatementEntry d owner
      (StructuralJoint (rawContextSites (footprintDesign d owner)
        (S n) (S remaining) context (SIf ann q x yes no))) h)
    (match no with Some z => alternatives z | None => ([], None) end) env).
  { destruct no as [z|]; [|split; [constructor|exact I]].
    apply structural_alternatives_entry. intro height.
    eapply statement_entry_mono; [|exact (Raw b2 safe env
      z scope height No Safe)].
    intros site actual J. eapply structural_joint_mono; [|exact J].
    intros pair Member. cbn [rawContextSites]. rewrite Split. right. apply in_or_app. now right. }
  destruct N as [Tests Default]. split; [|exact Default]. constructor; [|exact Tests].
  split; [|exact Y]. intros site Member. cbn [TestSites] in Member.
  destruct Member as [<-|[]]. exists [safe], safe. split.
  - cbn [rawContextSites]. rewrite Split. now left.
  - split; [now left|exact Safe].
Qed.

Lemma structural_forget_avoids context symbols :
  ContextAvoids symbols (forgetSymbols context symbols).
Proof.
  intros k v Known. rewrite forget_symbols_lookup in Known.
  destruct (in_dec symbol_id_eq_dec (slotSymbol k) symbols);
    [discriminate|assumption].
Qed.

Lemma structural_joint_decorated context symbols allowed site actual :
  In site allowed /\ PartialContextExtends (forgetSymbols context symbols) actual ->
  StructuralJoint
    (map (fun site => (site, [forgetSymbols context symbols])) allowed) site actual.
Proof.
  intros [Member Ext]. exists [forgetSymbols context symbols],
    (forgetSymbols context symbols). split.
  - apply in_map_iff. exists site. auto.
  - split; [now left|exact Ext].
Qed.

Theorem structural_sequence_fallback d owner context (env : PartialEnv) xs scope mode h :
  WFSeq d (InstanceOwner owner) scope mode xs -> PartialContextExtends context env ->
  MaskedSeqEntry (runStmtPartial d owner h)
    (MaskedStatementEntry d owner
      (StructuralJoint
        (map (fun site => (site, [forgetSymbols context (mutatedSeq xs)]))
          (seqSites xs))) h) xs env.
Proof.
  intros Well Ext stmt tail actual Prefix.
  assert (Safe : PartialContextExtends (forgetSymbols context (mutatedSeq xs)) env).
  { eapply partial_context_extends_trans_env; [apply forget_symbols_weakens|exact Ext]. }
  pose proof (structural_forget_avoids context (mutatedSeq xs)) as Avoid.
  destruct (attempt_context_seq_prefix d owner (mutatedSeq xs)
    (forgetSymbols context (mutatedSeq xs)) h xs env (SCons stmt tail) actual
    Avoid (fun i I => I) Safe Prefix) as [Sites [Mut Current]].
  assert (WellRest : WFSeq d (InstanceOwner owner) scope mode (SCons stmt tail)).
  { clear -Well Prefix. induction Prefix; auto. cbn [WFSeq] in IHPrefix. tauto. }
  eapply statement_entry_mono.
  - intros site reached Ready. apply structural_joint_decorated, Ready.
  - eapply statement_entry_invariant with (symbols := mutatedSeq xs).
    + exists scope. cbn [WFSeq] in WellRest. tauto.
    + intros site Member. apply Sites, in_or_app. now left.
    + intros i Member. apply Mut, in_or_app. now left.
    + exact Avoid.
    + exact Current.
Qed.

Theorem structural_arms_fallback d owner context (env : PartialEnv) arms scope h :
  WFArms d (InstanceOwner owner) scope arms -> PartialContextExtends context env ->
  MaskedChoiceEntry
    (StructuralJoint
      (map (fun site => (site, [forgetSymbols context (mutatedArms arms)]))
        (armSites arms)))
    (MaskedStatementEntry d owner
      (StructuralJoint
        (map (fun site => (site, [forgetSymbols context (mutatedArms arms)]))
          (armSites arms))) h) (cases arms) env.
Proof.
  intros Well Ext.
  assert (Safe : PartialContextExtends (forgetSymbols context (mutatedArms arms)) env).
  { eapply partial_context_extends_trans_env; [apply forget_symbols_weakens|exact Ext]. }
  eapply choice_entry_mono.
  - intros site actual Ready. apply structural_joint_decorated, Ready.
  - intros stmt actual Entry. eapply statement_entry_mono; [|exact Entry].
    intros site reached Ready. apply structural_joint_decorated, Ready.
  - eapply attempt_choice_entry with (symbols := mutatedArms arms).
    + eapply ready_cases; [exact Well|]. intros site I. exact I.
    + intros i Outside. apply cases_frame, Outside.
    + intros stmt [W Sites] Mut. eapply statement_entry_invariant;
        [exact W|exact Sites|exact Mut|apply structural_forget_avoids|exact Safe].
    + exact Safe.
Qed.
