From Stdlib Require Import List Lia Bool.
Require Import Cyclith.Check.Access.
Require Import Cyclith.Check.Core.CoreWF.
From Cyclith.Activation.Exec Require Import HMap Value Operands Operators.
From Cyclith.Activation.Spec Require Import Operands Control.
From Cyclith.Activation.Masked Require Import Storage Eval Control Statement.
Require Import Cyclith.Runtime.Trace.SelectorConstancy.
Require Import Cyclith.Runtime.Trace.StatementView.
Require Import Cyclith.Runtime.Trace.ContextCoverage.
Require Import Cyclith.Runtime.Trace.ForContextAlignment.
Require Import Cyclith.Runtime.Trace.ContextFrame.
Require Import Cyclith.Runtime.Trace.PlannerAttempt.
Require Import Cyclith.Runtime.Trace.StructuralPlannerEntry.
Require Import Cyclith.Runtime.Trace.ForPlannerEntry.
Require Import Cyclith.Runtime.Trace.RepeatPlannerEntry.
Import ListNotations.

(* The public interface retains a joint site/context witness: neither membership
   can be chosen independently of the other.  The recursive correspondence below
   is parameterized by planner fuel and budget, independently of execution fuel.
   Its semantic-attempt premise does not require completion of the final action. *)
Definition MaskedPlannedContext (plan : list ContextSite) (site : Site) (actual : PartialEnv) :=
  exists contexts planned, In (site, contexts) plan /\
    In planned contexts /\ PartialContextExtends planned actual.

Lemma planned_context_mono first second site actual :
  incl first second -> MaskedPlannedContext first site actual ->
  MaskedPlannedContext second site actual.
Proof.
  intros Sub [contexts [planned [Member Rest]]].
  exists contexts, planned. split; [apply Sub, Member|exact Rest].
Qed.

Lemma planned_context_entry_zero d owner scope context (env : PartialEnv) fuel budget stmt :
  WFStmt d (InstanceOwner owner) scope stmt ->
  MaskedStatementEntry d owner
    (MaskedPlannedContext (rawContextSites (footprintDesign d owner) fuel budget context stmt))
    0 stmt env.
Proof. intro F. split; [now exists scope|exact I]. Qed.

Lemma planned_context_observe_cons site context tail actual :
  PartialContextExtends context actual ->
  MaskedPlannedContext ((site, [context]) :: tail) site actual.
Proof.
  intro Ext. exists [context], context. split; [now left|]. split; [now left|exact Ext].
Qed.

Lemma planned_context_map shape contexts site planned actual :
  In site shape -> In planned contexts -> PartialContextExtends planned actual ->
  MaskedPlannedContext (map (fun site => (site, contexts)) shape) site actual.
Proof.
  intros Site Inside Ext. exists contexts, planned. split.
  - apply in_map_iff. exists site. auto.
  - auto.
Qed.

Lemma planned_context_decorate context stmt site actual :
  In site (sites stmt) -> PartialContextExtends context actual ->
  MaskedPlannedContext (decorate context stmt) site actual.
Proof.
  intros Site Ext. eapply planned_context_map; [exact Site|now left|exact Ext].
Qed.

Lemma planned_context_raw_lift d fuel budget context stmt site actual :
  MaskedPlannedContext (rawContextSites d fuel budget context stmt) site actual ->
  MaskedPlannedContext (contextSites d fuel budget context stmt) site actual.
Proof.
  intros [contexts [planned [Member [Inside Ext]]]].
  destruct (raw_context_member_lift _ _ _ _ _ _ _ _ Member Inside)
    as [merged [MemberMerged InsideMerged]].
  exists merged, planned. auto.
Qed.

Lemma planner_fallback_entry d owner scope context (env : PartialEnv) h stmt :
  WFStmt d (InstanceOwner owner) scope stmt -> PartialContextExtends context env ->
  MaskedStatementEntry d owner
    (MaskedPlannedContext (decorate (stableContext context stmt) stmt)) h stmt env.
Proof.
  intros F Ext. eapply statement_entry_mono;
    [|exact (statement_entry_fallback d owner scope h stmt context env F Ext)].
  intros site actual [Site E]. now apply planned_context_decorate.
Qed.

Lemma raw_context_atomic_entry d owner scope context (env : PartialEnv) n remaining h s :
  WFStmt d (InstanceOwner owner) scope s -> PartialContextExtends context env ->
  (match s with SNull _ | SDeclare _ _ _ | SAssign _ | SIncDec _ _ _ _ _ |
     SReturn _ _ => True | _ => False end) ->
  MaskedStatementEntry d owner
    (MaskedPlannedContext (rawContextSites (footprintDesign d owner) (S n) (S remaining) context s))
    h s env.
Proof.
  intros F Ext Atomic. destruct h as [|h]; cbn [MaskedStatementEntry];
    split; try (now exists scope); [exact I|].
  destruct s; try contradiction; cbn [MaskedStatementEntry rawContextSites].
  - exact I.
  - intros site Site. apply planned_context_decorate; [exact Site|].
    now apply partial_context_extends_forgetLocal.
  - intros site Site. apply planned_context_decorate; assumption.
  - intros site Site. apply planned_context_decorate; assumption.
Qed.

Theorem masked_context_planner_entry d owner (W : WF d) fuel :
  (forall budget context stmt scope (env : PartialEnv) h,
    WFStmt d (InstanceOwner owner) scope stmt -> PartialContextExtends context env ->
    MaskedStatementEntry d owner
      (MaskedPlannedContext (rawContextSites (footprintDesign d owner) fuel budget context stmt)) h stmt env) /\
  (forall budget context xs scope mode (env : PartialEnv) h,
    WFSeq d (InstanceOwner owner) scope mode xs -> PartialContextExtends context env ->
    MaskedSeqEntry (runStmtPartial d owner h)
      (MaskedStatementEntry d owner
        (MaskedPlannedContext (contextSeqSites (footprintDesign d owner) fuel budget context xs)) h) xs env) /\
  (forall budget context arms scope (env : PartialEnv) h,
    WFArms d (InstanceOwner owner) scope arms -> PartialContextExtends context env ->
    MaskedChoiceEntry (MaskedPlannedContext (contextArmSites (footprintDesign d owner) fuel budget context arms))
      (MaskedStatementEntry d owner
        (MaskedPlannedContext (contextArmSites (footprintDesign d owner) fuel budget context arms)) h)
      (cases arms) env).
Proof.
  induction fuel as [|n [Raw [Seq Arms]]].
  - split; [|split].
    + intros budget context stmt scope env h F Ext.
      eapply planner_fallback_entry; eauto.
    + intros budget context xs scope mode env h F Ext.
      eapply structural_sequence_fallback; eauto.
    + intros budget context arms scope env h F Ext.
      eapply structural_arms_fallback; eauto.
  - split; [|split].
    + intros budget context stmt scope env h F Ext.
      destruct budget as [|remaining].
      { eapply planner_fallback_entry; [exact F|exact Ext]. }
      destruct h as [|h]; [now apply planned_context_entry_zero with (scope:=scope)|].
      destruct stmt as [ann|ann blockScope name xs|ann symbol init|assignment|
        ann target op form conversion|ann qualifier x yes no|ann mode qualifier x arms|
        ann loopScope init stop steps body|ann loopScope x dims body|ann x body|ann value].
      all: try (eapply raw_context_atomic_entry; [exact F|exact Ext|exact I]).
      * split; [now exists scope|]. cbn [MaskedStatementEntry rawContextSites].
        exact (Seq remaining context xs blockScope None env h (proj2 F) Ext).
      * eapply structural_if_positive; eauto.
      * split; [now exists scope|]. cbn [MaskedStatementEntry rawContextSites]. split.
        -- apply planned_context_observe_cons. eapply partial_context_extends_trans_env;
             [apply forget_symbols_weakens|exact Ext].
        -- assert (Safe : PartialContextExtends (stableContext context (SCase ann mode qualifier x arms)) env).
           { eapply partial_context_extends_trans_env; [apply forget_symbols_weakens|exact Ext]. }
           eapply choice_entry_mono; [| |exact (Arms remaining _ arms scope env h (proj2 F) Safe)].
           ++ intros site actual J. eapply planned_context_mono; [|exact J].
              intros pair M. now right.
           ++ intros child actual Entry. eapply statement_entry_mono; [|exact Entry].
              intros site reached J. eapply planned_context_mono; [|exact J].
              intros pair M. now right.
      * cbn [rawContextSites].
        destruct (avoids (headerSymbols init ++ headerSymbols steps) (mutatedSymbols body) &&
          noEarlyReturn body) eqn:Guard.
        -- apply andb_true_iff in Guard. destruct Guard as [Avoid Return].
           destruct (contextHeaders (footprintDesign d owner) (stableContext context body) init)
             as [start|] eqn:Init; [|eapply planner_fallback_entry; [exact F|exact Ext]].
           destruct (forContexts (footprintDesign d owner) remaining stop steps start)
             as [tests|] eqn:Tests; [|eapply planner_fallback_entry; [exact F|exact Ext]].
           eapply expanded_for_plan_entry; eauto using statement_entry_mono.
        -- eapply planner_fallback_entry; [exact F|exact Ext].
      * cbn [rawContextSites].
        destruct (avoids
          (flat_map (fun dim => match iterator_symbol dim with Some i => [i] | None => [] end) dims)
          (mutatedSymbols body) && noEarlyReturn body &&
          N.leb (visits dims) (N.of_nat remaining)) eqn:Guard.
        -- apply andb_true_iff in Guard. destruct Guard as [Guard _].
           apply andb_true_iff in Guard. destruct Guard as [Avoid _].
           eapply expanded_each_plan_entry; [now exists scope|exact Ext|exact Avoid|].
           intros. apply Raw with (scope:=loopScope); [exact (proj2 (proj2 (proj2 (proj2 F))))|assumption].
        -- eapply planner_fallback_entry; [exact F|exact Ext].
      * cbn [rawContextSites].
        destruct (contextExpr (footprintDesign d owner) context x) as [v| | | |] eqn:Expr;
          try (eapply planner_fallback_entry; [exact F|exact Ext]).
        destruct (asIndex (footprintDesign d owner) (exprType x) v) as [count| | | |] eqn:Count;
          try (eapply planner_fallback_entry; [exact F|exact Ext]).
        destruct (noEarlyReturn body && N.leb (Z.to_N count) (N.of_nat remaining)) eqn:Guard;
          [|eapply planner_fallback_entry; [exact F|exact Ext]].
        eapply expanded_repeat_plan_entry; [now exists scope|exact Ext|exact Expr|exact Count|].
        intros. apply Raw with (scope:=scope); [exact (proj2 F)|assumption].
    + intros [|remaining] context xs scope mode env h F Ext.
      { eapply structural_sequence_fallback; [exact F|exact Ext]. }
      eapply structural_sequence_positive; eauto.
    + intros [|remaining] context arms scope env h F Ext.
      { eapply structural_arms_fallback; [exact F|exact Ext]. }
      eapply structural_arms_positive; eauto.
Qed.

Theorem masked_process_context_entry d (W : WF d) p h pe :
  WFStmt d (InstanceOwner (process_owner p)) (process_scope p) (process_body p) ->
  MaskedStatementEntry d (process_owner p)
    (MaskedPlannedContext (processContextSites d p))
    h (process_body p) pe.
Proof.
  intro F. eapply statement_entry_mono; [apply planned_context_raw_lift|].
  apply (proj1 (masked_context_planner_entry d (process_owner p) W footprintBudget))
    with (scope:=process_scope p); [exact F|apply partial_context_extends_empty].
Qed.
