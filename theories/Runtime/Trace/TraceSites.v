From Stdlib Require Import List.
Require Import Cyclith.Activation.Exec.Operands.
Require Import Cyclith.Activation.Spec.Rules.
Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.Address Cyclith.Activation.Exec.Statement Cyclith.Activation.Exec.HMap Cyclith.Activation.Exec.Value.
Require Import Cyclith.Activation.Spec.Address Cyclith.Activation.Spec.Assignment Cyclith.Activation.Spec.Statement Cyclith.Activation.Spec.Control Cyclith.Activation.Spec.Eval.
Require Import Cyclith.Check.Access.
Require Import Cyclith.Activation.Spec.Trace.
Require Import Cyclith.Activation.Proofs.Trace.
Require Import Cyclith.Activation.Proofs.Address.
Require Import Cyclith.Activation.Proofs.Statement.
Import ListNotations.

Definition eventKind k := match k with
  | Blocking => EventBlocking | Nonblocking => EventNonblocking end.

(* The witness uses the native runner and the environment at the store, not
   the activation's initial environment (which loops and blocking writes change). *)
Definition ResolvedSite d owner ss (event : WriteEvent) :=
  exists k l h env,
    In (Store k l) ss /\
    fst (fst event) = eventKind k /\
    resolveTarget d owner (statementBody (runStmt d owner h)) env l =
      Done (snd (fst event)).

Definition EventsSatisfy (P : WriteEvent -> Prop) (a : TracedAction) :=
  forall e out ws events, a e out ws events -> forall event, In event events -> P event.

Lemma events_skip P : EventsSatisfy P TracedSkip.
Proof. intros e out ws events [_ ->] event []. Qed.

Lemma events_then P a b : EventsSatisfy P a -> EventsSatisfy P b ->
  EventsSatisfy P (TracedThen a b).
Proof.
  intros A B e out ws events [first [prefix [before [F T]]]] event I.
  destruct first as [v|mid].
  - destruct T as [_ [_ ->]]. eauto.
  - destruct T as [rest [after [R [_ ->]]]].
    apply in_app_or in I. destruct I; eauto.
Qed.

Fixpoint wf_store_site d o scope s {struct s} :
  WFStmt d o scope s -> forall k l, In (Store k l) (sites s) ->
  exists shape, WFTarget d o l shape
with wf_seq_store_site d o scope header xs {struct xs} :
  WFSeq d o scope header xs -> forall k l, In (Store k l) (seqSites xs) ->
  exists shape, WFTarget d o l shape
with wf_arm_store_site d o scope arms {struct arms} :
  WFArms d o scope arms -> forall k l, In (Store k l) (armSites arms) ->
  exists shape, WFTarget d o l shape.
Proof.
  - destruct s as [a|a j name xs|a i init|a|a l op form cv|a q x yes no|
      a mode q x arms|a j init stop steps loop|a j x dims loop|a x loop|a x];
      cbn [WFStmt sites]; intros W k target I.
    + contradiction.
    + destruct W as [_ W]. exact (wf_seq_store_site d o j None xs W k target I).
    + destruct init; cbn [optSite] in I; [destruct I as [E|[]]; discriminate|contradiction].
    + destruct I as [E|[E|[]]]; [inversion E; subst|discriminate].
      destruct W as [_ [_ [shape [T _]]]]. eauto.
    + destruct I as [E|[E|[]]]; [inversion E; subst|discriminate].
      destruct W as [_ [_ [_ [_ A]]]].
      destruct A as [_ [_ [shape [T _]]]]. eauto.
    + destruct W as [_ [Y N]]. destruct I as [E|I]; [discriminate|].
      apply in_app_or in I. destruct I as [I|I].
      * eapply wf_store_site; eauto.
      * destruct no; [eapply wf_store_site; eauto|contradiction].
    + destruct I as [E|I]; [discriminate|]. destruct W as [_ W].
      exact (wf_arm_store_site d o scope arms W k target I).
    + destruct W as [_ [A [_ [B C]]]].
      apply in_app_or in I. destruct I as [I|I].
      * exact (wf_seq_store_site d o j (Some true) init A k target I).
      *
      apply in_app_or in I. destruct I as [I|I].
        -- destruct stop; cbn [optSite] in I; [destruct I as [E|[]]; discriminate|contradiction].
        -- apply in_app_or in I. destruct I as [I|I].
           ++ exact (wf_seq_store_site d o j (Some false) steps B k target I).
           ++ exact (wf_store_site d o j loop C k target I).
    + destruct I as [E|I]; [discriminate|]. destruct W as [_ [_ [_ [_ W]]]].
      exact (wf_store_site d o j loop W k target I).
    + destruct I as [E|I]; [discriminate|]. destruct W as [_ W].
      exact (wf_store_site d o scope loop W k target I).
    + destruct x; cbn [optSite] in I; [destruct I as [E|[]]; discriminate|contradiction].
  - destruct xs; cbn [WFSeq seqSites]; intros W k l I; [contradiction|].
    destruct W as [_ [A B]]. apply in_app_or in I.
    destruct I; [eapply wf_store_site|eapply wf_seq_store_site]; eauto.
  - destruct arms as [|a labels s rest|a s rest]; cbn [WFArms armSites];
      intros W k l I; [contradiction| |].
    + apply in_app_or in I. destruct I as [I|I].
      * apply in_flat_map in I. destruct I as [label [_ I]]. destruct label; cbn in I; [destruct I as [E|[]]; discriminate|contradiction].
      * apply in_app_or in I. destruct W as [A B].
        destruct I; [eapply wf_store_site|eapply wf_arm_store_site]; eauto.
    + apply in_app_or in I. destruct W as [A B].
      destruct I; [eapply wf_store_site|eapply wf_arm_store_site]; eauto.
Qed.

Lemma events_weaken P Q a : (forall event, P event -> Q event) ->
  EventsSatisfy P a -> EventsSatisfy Q a.
Proof. intros M H e out ws events T event I. apply M. eapply H; eauto. Qed.

Fixpoint seqStatements xs := match xs with
  | SNil => [] | SCons s rest => s :: seqStatements rest end.

Lemma events_seq P step xs :
  (forall s, In s (seqStatements xs) -> EventsSatisfy P (step s)) ->
  EventsSatisfy P (TracedExecutesSeq step xs).
Proof.
  induction xs; intro H; cbn [TracedExecutesSeq]; [apply events_skip|].
  apply events_then; [apply H; now left|apply IHxs; intros; apply H; now right].
Qed.

Lemma seq_site_member xs s : In s (seqStatements xs) ->
  forall site, In site (sites s) -> In site (seqSites xs).
Proof.
  induction xs; cbn; [tauto|]. intros [<-|I] site J;
    apply in_or_app; [now left|right; eauto].
Qed.

Lemma events_iterates P test a n : EventsSatisfy P a -> forall j,
  EventsSatisfy P (TracedIterates test a n j).
Proof.
  intro A. induction n as [|n IH]; intros j e out ws events [next [T R]];
    destruct next; cbn in R.
  - contradiction.
  - eapply events_skip; exact R.
  - eapply events_then; [exact A|apply IH|exact R].
  - eapply events_skip; exact R.
Qed.

(* Choice selection cannot invent a statement, even with exclusive choices,
   a default in the middle, or a flattened unqualified else-if chain. *)
Lemma selects_member d owner body env sel q xs fallback found s :
  Selects d owner body env sel q xs fallback found (Some s) ->
  In s (map snd xs) \/ fallback = Some s \/ found = Some s.
Proof.
  revert found. induction xs as [|[t x] xs IH]; intros found H; cbn [Selects] in H.
  - destruct found, fallback; intuition congruence.
  - destruct H as [b [_ H]]. destruct b.
    + destruct (exclusive q).
      * destruct found; [contradiction|]. specialize (IH _ H). cbn. intuition congruence.
      * cbn. left. left. congruence.
    + specialize (IH _ H). cbn. tauto.
Qed.

Definition ChoiceProperty (P : Stmt -> Prop) (cs : Choices) :=
  (forall t s, In (t,s) (fst cs) -> P s) /\
  (forall s, snd cs = Some s -> P s).

Lemma events_branch P d owner body step sel q cs :
  ChoiceProperty (fun s => EventsSatisfy P (step s)) cs ->
  EventsSatisfy P (TracedBranch d owner body step sel q cs).
Proof.
  intros [A B] env out ws events [selected [S R]]. destruct selected as [s|].
  - apply selects_member in S. destruct S as [I|[E|E]].
    + apply in_map_iff in I. destruct I as [[t x] [E I]]. cbn in E. subst x.
      exact (A t s I env out ws events R).
    + exact (B s E env out ws events R).
    + discriminate.
  - eapply events_skip; exact R.
Qed.

Lemma resolved_site_mono d owner xs ys event :
  (forall k l, In (Store k l) xs -> In (Store k l) ys) ->
  ResolvedSite d owner xs event -> ResolvedSite d owner ys event.
Proof.
  intros M [k [l [h [env [I R]]]]]. exists k,l,h,env. auto.
Qed.

Lemma alternatives_property (P : Stmt -> Prop) s :
  (forall x, (forall site, In site (sites x) -> In site (sites s)) -> P x) ->
  ChoiceProperty P (alternatives s).
Proof.
  revert s P. fix IH 1. intros s P H.
  destruct s as [a|a j name xs|a i init|a|a l op form cv|a q x yes no|
    a mode q x arms|a j init stop steps loop|a j x dims loop|a x loop|a x];
    try solve [split; cbn; [intros t z []|intros z E; inversion E; subst; apply H; auto]].
  destruct q; try solve [split; cbn; [intros t z []|intros z E; inversion E; subst; apply H; auto]].
  cbn [alternatives prependTest fst snd]. destruct no as [z|].
  - destruct (IH z P) as [A B].
    + intros u U. apply H. intros site I. cbn [sites]. right.
      apply in_or_app. right. apply U; exact I.
    + split.
      * intros t u [E|I].
        -- inversion E; subst. apply H. intros site I. cbn [sites]. right.
           apply in_or_app; now left.
        -- eauto.
      * exact B.
  - split; cbn; [|intros z E; discriminate]. intros t u [E|[]].
    inversion E; subst. apply H. intros site I. cbn [sites]. right.
    apply in_or_app; now left.
Qed.

Lemma branches_property P x yes no :
  (forall site, In site (sites yes) -> P site) ->
  (forall s, no = Some s -> forall site, In site (sites s) -> P site) ->
  ChoiceProperty (fun s => forall site, In site (sites s) -> P site)
    (branches x yes no).
Proof.
  intros Y N. unfold branches, prependTest. destruct no as [s|]; cbn.
  - destruct (alternatives_property (fun s => forall site, In site (sites s) -> P site) s)
      as [A B].
    + intros z Z site I. eapply N; [reflexivity|apply Z; exact I].
    + split; [intros t z [E|I]; [inversion E; subst; exact Y|eauto]|exact B].
  - split; [intros t z [E|[]]; inversion E; subst; exact Y|intros z E; discriminate].
Qed.

Lemma cases_property P arms :
  (forall site, In site (armSites arms) -> P site) ->
  ChoiceProperty (fun s => forall site, In site (sites s) -> P site) (cases arms).
Proof.
  induction arms as [|a ls s rest IH|a s rest IH]; intro H; cbn [cases prependTest fst snd].
  - split; [intros t s []|intros s E; discriminate].
  - destruct IH as [A B].
    + intros site I. apply H. cbn [armSites]. apply in_or_app; right.
      apply in_or_app; now right.
    + split.
      * intros t z [E|I]; [inversion E; subst|eauto]. intros site I. apply H.
        cbn [armSites]. apply in_or_app; right. apply in_or_app; now left.
      * exact B.
  - destruct IH as [A B].
    + intros site I. apply H. cbn [armSites]. apply in_or_app; now right.
    + split; [exact A|]. intros z E. inversion E; subst. intros site I. apply H.
      cbn [armSites]. apply in_or_app; now left.
Qed.

Lemma issues_resolved_site d owner n env s kind out ws events ss l :
  Captures d owner (FunctionStep (Derives d owner n)) env s =
    (fun a v => Cyclith.Activation.Spec.Address.Resolves d owner (FunctionStep (Derives d owner n)) env l a /\
      match s with
      | SAssign a => Eval d owner (FunctionStep (Derives d owner n)) env (rhsView a) v
      | _ => exists x y, Eval d owner (FunctionStep (Derives d owner n)) env
          (targetView l) (VBits x) /\ StepsByOne
          (match s with SIncDec _ _ op _ _ => op | _ => Increment end) x y /\ v = VBits y
      end) ->
  In (Store kind l) ss ->
  TracedIssues d owner (FunctionStep (Derives d owner n)) env s kind out ws events ->
  forall event, In event events -> ResolvedSite d owner ss event.
Proof.
  intros C I T event E. apply traced_issues_retains_event in T.
  destruct T as [a [v [T ->]]]. destruct E as [<-|[]].
  exists kind,l,n,env. split; [exact I|]. split; [reflexivity|].
  apply (target_exact d owner (FunctionStep (Derives d owner n))
    (statementBody (runStmt d owner n)) env l a).
  - intros; apply function_exact.
  - rewrite C in T. exact (proj1 T).
Qed.

Theorem traced_derives_sites d owner h s :
  EventsSatisfy (ResolvedSite d owner (sites s)) (TracedDerives d owner h s).
Proof.
  revert s. induction h as [|n IH]; intro s.
  - intros e out ws events [].
  - cbn [TracedDerives].
    assert (Lift : forall ss t,
      (forall k l, In (Store k l) (sites t) -> In (Store k l) ss) ->
      EventsSatisfy (ResolvedSite d owner ss) (TracedDerives d owner n t)).
    { intros ss t M. eapply events_weaken; [intros; eapply resolved_site_mono; eauto|apply IH]. }
    assert (Seq : forall ss xs,
      (forall k l, In (Store k l) (seqSites xs) -> In (Store k l) ss) ->
      EventsSatisfy (ResolvedSite d owner ss)
        (TracedExecutesSeq (TracedDerives d owner n) xs)).
    { intros ss xs M. apply events_seq. intros t I. apply Lift.
      intros k l J. apply M. eapply seq_site_member; eauto. }
    destruct s as [a|a j name xs|a i init|a|a l op form cv|a q x yes no|
      a mode q x arms|a j init stop steps loop|a j x dims loop|a x loop|a x];
      cbn [TracedExecutes sites].
    + apply events_skip.
    + apply Seq; auto.
    + intros e out ws events [after [_ T]]. eapply events_skip; exact T.
    + intros e out ws events [_ T]. eapply issues_resolved_site with (s := SAssign a) (l := assignment_target a);
        [reflexivity|now left|exact T].
    + intros e out ws events T. eapply issues_resolved_site with (s := SIncDec a l op form cv) (l := l);
        [reflexivity|now left|exact T].
    + apply events_branch. destruct (branches_property
        (fun site => In site (Observe x :: sites yes ++
          match no with Some z => sites z | None => [] end)) x yes no) as [A B].
      * intros site I. right. apply in_or_app; now left.
      * intros z E site I. subst no. right. apply in_or_app; now right.
      * split.
        -- intros t z I. apply Lift. intros k l J. eapply A; eauto.
        -- intros z E. apply Lift. intros k l J. eapply B; eauto.
    + intros e out ws events [v [_ T]].
      eapply events_branch; [|exact T].
      destruct (cases_property (fun site => In site (Observe x :: armSites arms)) arms)
        as [A B]; [intros site I; now right|].
      split.
      * intros t z I. apply Lift. intros k l J. eapply A; eauto.
      * intros z E. apply Lift. intros k l J. eapply B; eauto.
    + apply events_then.
      * apply Seq. intros k l I. apply in_or_app; now left.
      * apply events_iterates. apply events_then.
        -- apply Lift. intros k l I. apply in_or_app; right.
           apply in_or_app; right. apply in_or_app; now right.
        -- apply Seq. intros k l I. apply in_or_app; right.
           apply in_or_app; right. apply in_or_app; now left.
    + apply events_iterates. apply Lift. intros k l I; now right.
    + intros e out ws events [v [p [_ [_ T]]]].
      apply (events_iterates (ResolvedSite d owner (Observe x :: sites loop)) _ _ n
        (Lift (Observe x :: sites loop) loop (fun k l I => or_intror I)) 0%N e out ws events T).
    + destruct x; [|intros env0 out ws events []].
      intros env0 out ws events [v [_ [_ [_ ->]]]] event [].
Qed.

Theorem traced_derives_wf_sites d owner h scope s e out ws events event :
  WFStmt d (InstanceOwner owner) scope s ->
  TracedDerives d owner h s e out ws events -> In event events ->
  exists k l shape n env,
    In (Store k l) (sites s) /\ fst (fst event) = eventKind k /\
    WFTarget d (InstanceOwner owner) l shape /\
    resolveTarget d owner (statementBody (runStmt d owner n)) env l =
      Done (snd (fst event)).
Proof.
  intros W T I. destruct (traced_derives_sites d owner h s e out ws events T event I)
    as [k [l [n [env [S [K R]]]]]].
  destruct (wf_store_site d (InstanceOwner owner) scope s W k l S) as [shape L].
  exists k,l,shape,n,env. auto.
Qed.

Corollary traced_activation_wf_sites d h p scope e out ws events event :
  WFStmt d (InstanceOwner (process_owner p)) scope (process_body p) ->
  TracedActivation d h p e out ws events -> In event events ->
  exists k l shape n env,
    In (Store k l) (sites (process_body p)) /\
    fst (fst event) = eventKind k /\
    WFTarget d (InstanceOwner (process_owner p)) l shape /\
    resolveTarget d (process_owner p)
      (statementBody (runStmt d (process_owner p) n)) env l =
      Done (snd (fst event)).
Proof. intros W T I. eapply traced_derives_wf_sites; eauto. Qed.

(* This projection keeps issued blocking writes too. It is deliberately not
   the native deferred-write log, which omits blocking events. *)
Definition issuedTraceWrites (blockingOnly : bool) (events : Trace) : Writes :=
  flat_map (fun event => match fst (fst event) with
    | EventBlocking => [(snd (fst event),snd event)]
    | EventNonblocking => if blockingOnly then [] else [(snd (fst event),snd event)]
    end) events.

Lemma issued_trace_write_member blockingOnly events w :
  In w (issuedTraceWrites blockingOnly events) ->
  exists event, In event events /\ w = (snd (fst event),snd event) /\
    (blockingOnly = true -> fst (fst event) = EventBlocking).
Proof.
  unfold issuedTraceWrites. intros I. apply in_flat_map in I.
  destruct I as [[[kind addr] value] [I J]]. cbn in J.
  destruct kind.
  - destruct J as [<-|[]]. exists (EventBlocking,addr,value).
    split; [exact I|]. split; [reflexivity|intros; reflexivity].
  - destruct blockingOnly; [contradiction|]. destruct J as [<-|[]].
    exists (EventNonblocking,addr,value). split; [exact I|].
    split; [reflexivity|discriminate].
Qed.

Lemma body_writes_site d p blockingOnly k l span :
  In (Store k l) (sites (process_body p)) ->
  (blockingOnly = true -> k = Blocking) -> In span (writes d l) ->
  In span (bodyWrites d blockingOnly p).
Proof.
  intros S K I. unfold bodyWrites. apply in_flat_map.
  exists (Store k l). split; [exact S|]. destruct k; cbn; [exact I|].
  destruct blockingOnly; [specialize (K eq_refl); discriminate|exact I].
Qed.

(* Local destinations are included above; shared-instance lane coverage must
   use an instance projection rather than coverage of all issued writes. *)

Fixpoint wf_procedural_site d o scope s {struct s} :
  WFStmt d o scope s -> forall k l, In (Store k l) (sites s) ->
  Forall (fun i => HasRow (symbol_table d) i (Procedural k)) (destinations l)
with wf_seq_procedural_site d o scope header xs {struct xs} :
  WFSeq d o scope header xs -> forall k l, In (Store k l) (seqSites xs) ->
  Forall (fun i => HasRow (symbol_table d) i (Procedural k)) (destinations l)
with wf_arm_procedural_site d o scope arms {struct arms} :
  WFArms d o scope arms -> forall k l, In (Store k l) (armSites arms) ->
  Forall (fun i => HasRow (symbol_table d) i (Procedural k)) (destinations l).
Proof.
  - destruct s as [a|a j name xs|a i init|a|a l op form cv|a q x yes no|
      a mode q x arms|a j init stop steps loop|a j x dims loop|a x loop|a x];
      cbn [WFStmt sites]; intros W k target I.
    + contradiction.
    + destruct W as [_ W]. exact (wf_seq_procedural_site d o j None xs W k target I).
    + destruct init; cbn [optSite] in I; [destruct I as [E|[]]; discriminate|contradiction].
    + destruct I as [E|[E|[]]]; [inversion E; subst|discriminate].
      exact (proj1 (proj2 W)).
    + destruct I as [E|[E|[]]]; [inversion E; subst|discriminate].
      destruct W as [_ [_ [_ [_ A]]]]. exact (proj1 (proj2 A)).
    + destruct W as [_ [Y N]]. destruct I as [E|I]; [discriminate|].
      apply in_app_or in I. destruct I as [I|I].
      * eapply wf_procedural_site; eauto.
      * destruct no; [eapply wf_procedural_site; eauto|contradiction].
    + destruct I as [E|I]; [discriminate|]. destruct W as [_ W].
      exact (wf_arm_procedural_site d o scope arms W k target I).
    + destruct W as [_ [A [_ [B C]]]].
      apply in_app_or in I. destruct I as [I|I].
      * exact (wf_seq_procedural_site d o j (Some true) init A k target I).
      * apply in_app_or in I. destruct I as [I|I].
        -- destruct stop; cbn [optSite] in I; [destruct I as [E|[]]; discriminate|contradiction].
        -- apply in_app_or in I. destruct I as [I|I].
           ++ exact (wf_seq_procedural_site d o j (Some false) steps B k target I).
           ++ exact (wf_procedural_site d o j loop C k target I).
    + destruct I as [E|I]; [discriminate|]. destruct W as [_ [_ [_ [_ W]]]].
      exact (wf_procedural_site d o j loop W k target I).
    + destruct I as [E|I]; [discriminate|]. destruct W as [_ W].
      exact (wf_procedural_site d o scope loop W k target I).
    + destruct x; cbn [optSite] in I; [destruct I as [E|[]]; discriminate|contradiction].
  - destruct xs; cbn [WFSeq seqSites]; intros W k l I; [contradiction|].
    destruct W as [_ [A B]]. apply in_app_or in I.
    destruct I; [eapply wf_procedural_site|eapply wf_seq_procedural_site]; eauto.
  - destruct arms as [|a labels s rest|a s rest]; cbn [WFArms armSites];
      intros W k l I; [contradiction| |].
    + apply in_app_or in I. destruct I as [I|I].
      * apply in_flat_map in I. destruct I as [label [_ I]]. destruct label; cbn in I;
          [destruct I as [E|[]]; discriminate|contradiction].
      * apply in_app_or in I. destruct W as [A B].
        destruct I; [eapply wf_procedural_site|eapply wf_arm_procedural_site]; eauto.
    + apply in_app_or in I. destruct W as [A B].
      destruct I; [eapply wf_procedural_site|eapply wf_arm_procedural_site]; eauto.
Qed.

Definition DeferredEvents (a : TracedAction) :=
  forall env out ws events, a env out ws events ->
    forall addr value, In (addr,value) ws -> In (EventNonblocking,addr,value) events.

Lemma deferred_skip : DeferredEvents TracedSkip.
Proof. intros env out ws events [[_ ->] _] addr value []. Qed.

Lemma deferred_then a b : DeferredEvents a -> DeferredEvents b ->
  DeferredEvents (TracedThen a b).
Proof.
  intros A B env out ws events [first [prefix [before [F R]]]] addr value I.
  destruct first as [v|mid].
  - destruct R as [_ [-> ->]]. eapply A; eauto.
  - destruct R as [rest [after [T [-> ->]]]]. apply in_app_or in I.
    apply in_or_app. destruct I; [left; eapply A|right; eapply B]; eauto.
Qed.

Lemma deferred_seq step : (forall s, DeferredEvents (step s)) ->
  forall xs, DeferredEvents (TracedExecutesSeq step xs).
Proof.
  intros H xs. induction xs; cbn [TracedExecutesSeq];
    [apply deferred_skip|apply deferred_then; auto].
Qed.

Lemma deferred_iterates test a n : DeferredEvents a -> forall j,
  DeferredEvents (TracedIterates test a n j).
Proof.
  intro A. induction n as [|n IH]; intros j env out ws events [next [_ R]];
    destruct next; cbn in R.
  - contradiction.
  - eapply deferred_skip; exact R.
  - eapply deferred_then; [exact A|apply IH|exact R].
  - eapply deferred_skip; exact R.
Qed.

Lemma deferred_branch d owner body step sel q cs :
  (forall s, DeferredEvents (step s)) ->
  DeferredEvents (TracedBranch d owner body step sel q cs).
Proof.
  intros H env out ws events [selected [_ R]]. destruct selected;
    [eapply H|eapply deferred_skip]; exact R.
Qed.

Lemma deferred_issues d owner body s kind :
  DeferredEvents (fun env => TracedIssues d owner body env s kind).
Proof.
  intros env out ws events [a [v [_ R]]]. destruct kind; cbn in R.
  - destruct R as [after [_ [_ [-> _]]]]. intros addr value [].
  - destruct R as [_ [-> ->]]. intros addr value [E|[]]. inversion E; now left.
Qed.

Theorem traced_derives_deferred_events d owner h s :
  DeferredEvents (TracedDerives d owner h s).
Proof.
  revert s. induction h as [|n IH]; intro s; [intros env out ws events []|].
  cbn [TracedDerives]. destruct s as [a|a j name xs|a i init|a|a l op form cv|
    a q x yes no|a mode q x arms|a j init stop steps loop|a j x dims loop|a x loop|a x];
    cbn [TracedExecutes].
  - apply deferred_skip.
  - apply deferred_seq; exact IH.
  - intros env out ws events [after [_ T]]. eapply deferred_skip; exact T.
  - intros env out ws events [_ T]. eapply deferred_issues; exact T.
  - apply deferred_issues.
  - apply deferred_branch; exact IH.
  - intros env out ws events [v [_ T]]. eapply deferred_branch; [exact IH|exact T].
  - apply deferred_then; [apply deferred_seq; exact IH|].
    apply deferred_iterates. apply deferred_then; [apply IH|apply deferred_seq; exact IH].
  - apply deferred_iterates, IH.
  - intros env out ws events [v [p [_ [_ T]]]].
    eapply deferred_iterates; [apply IH|exact T].
  - destruct x; [|intros env out ws events []].
    intros env out ws events [v [_ [_ [-> _]]]] addr value [].
Qed.

Corollary traced_activation_deferred_events d h p env out ws events addr value :
  TracedActivation d h p env out ws events -> In (addr,value) ws ->
  In (EventNonblocking,addr,value) events.
Proof. intros T I. eapply traced_derives_deferred_events; eauto. Qed.
