From Stdlib Require Import List Bool Lia.
From Cyclith.Activation.Exec Require Import Deposit Address Statement Operands Eval.
From Cyclith.Activation.Spec Require Import Storage Address.
Require Import Cyclith.Check.Check.
From Cyclith.Runtime Require Import Trace.WriteCoverage Trace.EnvViews Comb.ConcreteComb
  Core.State Trace.TargetSpan Trace.TraceSites.
Require Import Cyclith.Runtime.Trace.LaneExt.
From Cyclith.Activation.Proofs Require Import StorageLaws Operands Eval Address.
Import ListNotations.

(* These facts deliberately use actual table/footprint membership, rather than
   membership in the runtime driver enumerator. *)
Lemma comb_store_root_fits e l k v after :
  store e (RootAt l k) v = Done after -> ValueFits l v.
Proof.
  cbn [store]. intros [x [C E]]%next_done.
  apply checked_done in C. now destruct C as [-> C].
Qed.

(* In particular a checked child-input value is fitting before export. *)
Lemma comb_checked_root_value l value v : checked l value = Done v -> ValueFits l v.
Proof. intros [_ F]%checked_done. exact F. Qed.

Lemma comb_narrow_storage a t more probe :
  option_map storage (baseSpan (narrow a t more probe)) =
  option_map storage (baseSpan a).
Proof.
  unfold narrow. destruct a as [[s|] f args]; destruct f; cbn; auto.
  destruct (probe tt) as [[i n|i|i n]| | | |];
    destruct t as [[p|r l]|]; reflexivity.
Qed.

Lemma comb_target_writable d o target : WritePath d o target ->
  forall a span, In a (targets d target) -> baseSpan a = Some span ->
  exists decl, In (storage span,decl) (symbol_table d) /\ Writable (value_role decl).
Proof.
  induction target as [ann i|ann target IH sel|ann target IH fi|ann ts IH| |t IH ts J]
    using LValue_mut with (P0 := fun ts => WritePaths d o ts ->
      forall a span, In a (targetList d ts) -> baseSpan a = Some span ->
      exists decl, In (storage span,decl) (symbol_table d) /\ Writable (value_role decl)).
  - intros [decl [D [_ W]]] a span [<-|[]] E.
    cbn [baseSpan] in E. injection E as <-. exists decl. exact (conj D W).
  - intros W a span I E. apply in_map_iff in I. destruct I as [b [<- I]].
    assert (S : option_map storage (baseSpan
      (selectAccess d b (exprType (targetView target)) sel (selectionReads d sel))) =
      option_map storage (baseSpan b)).
    { unfold selectAccess. apply comb_narrow_storage. }
    rewrite E in S. destruct (baseSpan b) as [s|] eqn:B; [|discriminate].
    cbn in S. injection S as S. rewrite S. eapply IH; eassumption.
  - intros W a span I E. apply in_map_iff in I. destruct I as [b [<- I]].
    pose proof (comb_narrow_storage b None [] (fun _ => locateField d fi)) as S.
    rewrite E in S. destruct (baseSpan b) as [s|] eqn:B; [|discriminate].
    cbn in S. injection S as S. rewrite S. eapply IH; eassumption.
  - exact IH.
  - intros _ a span [].
  - intros [W V] a span I E. apply in_app_iff in I.
    destruct I; [eapply IH|eapply J]; eassumption.
Qed.

Lemma comb_writes_writable d o target span :
  WritePath d o target -> In span (writes d target) ->
  exists decl, In (storage span,decl) (symbol_table d) /\ Writable (value_role decl).
Proof.
  intros W I. apply in_flat_map in I. destruct I as [a [I M]].
  destruct (baseSpan a) as [s|] eqn:S; [|contradiction].
  destruct (shared d (storage s)); [|contradiction].
  destruct M as [<-|[]]. eapply comb_target_writable; eassumption.
Qed.

Lemma comb_writable_not_input d clocks owner s decl : WF d ->
  In (s,decl) (symbol_table d) -> Writable (value_role decl) ->
  ~ InputKey d clocks owner s.
Proof.
  intros W D R [_ [_ [p [_ [_ [_ [_ [other [L [_ Role]]]]]]]]]].
  apply (lookup_spec symbol_id_eq_dec _ _ _ (proj1 (proj2 (proj2 (proj1 W))))) in D.
  assert (decl=other) by congruence. subst other. rewrite Role in R. inversion R.
Qed.

Lemma comb_written_not_flops d owner s : CombWritten d s -> ~ FlopsKey d owner s.
Proof. intros C [_ [N _]]. exact (N C). Qed.

Lemma comb_continuous_written d entity c span :
  In (entity,c) (continuousItems d) -> In span (writes d (continuous_target c)) ->
  CombWritten d (storage span).
Proof.
  intros M I. exists (Flow (reads d (continuous_value c) ++ indices d (continuous_target c))
    (writes d (continuous_target c))), span. split; [|now split].
  unfold combFlows. apply in_or_app. right. apply in_or_app. left.
  apply in_map_iff. exists (entity,c). auto.
Qed.

Lemma comb_output_written d id p target ctx span :
  In (id,p,OutputValue target ctx) (connections d) -> In span (writes d target) ->
  CombWritten d (storage span).
Proof.
  intros M I. exists (Flow (portSpan d p :: indices d target) (writes d target)), span.
  split; [|now split].
  unfold combFlows. apply in_or_app. right. apply in_or_app. right.
  apply in_flat_map. exists (id,p,OutputValue target ctx). split; [exact M|now left].
Qed.

Lemma comb_process_written d id p span :
  In (id,p) (process_table d) -> combProcess p = true ->
  In span (bodyWrites d false p) -> CombWritten d (storage span).
Proof.
  intros M C I. exists (Flow (bodyReads d p) (bodyWrites d false p)), span.
  split; [|now split].
  unfold combFlows. apply in_or_app. left. apply in_flat_map.
  exists (id,p). split; [exact M|]. cbn [snd].
  assert (E : edgeProcess p = false).
  { unfold edgeProcess, combProcess in *. destruct (process_keyword p); congruence. }
  rewrite E. now left.
Qed.

Lemma comb_resolved_root_span d owner h env target shape l s : WF d ->
  WFTarget d (InstanceOwner owner) target shape ->
  resolveTarget d owner (expressionRunner d owner h) env target =
    Done (RootAt l (InstanceSlot s)) ->
  exists span, In span (writes d target) /\ storage span = s.
Proof.
  intros W T R. destruct target; cbn [resolveTarget] in R;
    repeat (apply next_done in R; destruct R as [? [? R]]); try discriminate.
  injection R as <- E.
  subst x0. apply destination_exact in H0.
  pose proof (storage_destination _ _ _ _ W H0) as S.
  destruct S as [[i [decl [Bad _]]]|[Eq Shared]]; [discriminate|].
  injection Eq as <-. eexists. unfold writes. cbn [targets flat_map baseSpan whole storage].
  rewrite Shared. split; [now left|reflexivity].
Qed.

Theorem comb_continuous_root_target d clocks owner h env entity c shape l s :
  StaticValid d -> In (entity,c) (continuousItems d) ->
  WFTarget d (InstanceOwner owner) (continuous_target c) shape ->
  resolveTarget d owner (expressionRunner d owner h) env (continuous_target c) =
    Done (RootAt l (InstanceSlot s)) ->
  SlotLayout d owner (InstanceSlot s) l /\
  ~ FlopsKey d owner s /\ ~ InputKey d clocks owner s.
Proof.
  intros [W _] M T R. split.
  - eapply resolved_root_layout; eauto.
  - destruct (comb_resolved_root_span _ _ _ _ _ _ _ _ W T R) as [span [I E]].
    rewrite <- E. split.
    + apply comb_written_not_flops. eapply comb_continuous_written; eassumption.
    + destruct (comb_writes_writable _ _ _ _ (proj1 T) I) as [decl [D V]].
      eapply comb_writable_not_input; eassumption.
Qed.

Theorem comb_output_root_target d clocks owner h env id p target ctx shape l s :
  StaticValid d -> In (id,p,OutputValue target ctx) (connections d) ->
  WFTarget d (InstanceOwner owner) target shape ->
  resolveTarget d owner (expressionRunner d owner h) env target =
    Done (RootAt l (InstanceSlot s)) ->
  SlotLayout d owner (InstanceSlot s) l /\
  ~ FlopsKey d owner s /\ ~ InputKey d clocks owner s.
Proof.
  intros [W _] M T R. split.
  - eapply resolved_root_layout; eauto.
  - destruct (comb_resolved_root_span _ _ _ _ _ _ _ _ W T R) as [span [I E]].
    rewrite <- E. split.
    + apply comb_written_not_flops. eapply comb_output_written; eassumption.
    + destruct (comb_writes_writable _ _ _ _ (proj1 T) I) as [decl [D V]].
      eapply comb_writable_not_input; eassumption.
Qed.

Lemma comb_body_writable d id p span : WF d ->
  In (id,p) (process_table d) -> In span (bodyWrites d false p) ->
  exists decl, In (storage span,decl) (symbol_table d) /\ Writable (value_role decl).
Proof.
  intros W M I. unfold bodyWrites in I. apply in_flat_map in I.
  destruct I as [site [S I]]. destruct site as [x|kind target]; [contradiction|].
  destruct (wf_store_site _ _ _ _ (wf_process_stmt _ _ _ W M) _ _ S) as [shape T].
  destruct kind; eapply comb_writes_writable; [exact (proj1 T)|exact I|exact (proj1 T)|exact I].
Qed.

(* Extraction looks only in InstanceSlot. EnvFits after the actual activation
   supplies ownership; no local lookup can justify an exported root. *)
Theorem comb_process_whole_target d clocks id p span after decl l v :
  StaticValid d -> In (id,p) (process_table d) -> combProcess p = true ->
  In span (bodyWrites d false p) ->
  EnvFits d (process_owner p) after ->
  table_lookup symbol_id_eq_dec (storage span) (symbol_table d) = Some decl ->
  shapeOf d (symbol_type decl) = Some l ->
  lookup after (InstanceSlot (storage span)) = Some v ->
  SlotLayout d (process_owner p) (InstanceSlot (storage span)) l /\
  ~ FlopsKey d (process_owner p) (storage span) /\
  ~ InputKey d clocks (process_owner p) (storage span) /\ ValueFits l v.
Proof.
  intros [W _] M C I F D L V.
  destruct (F _ _ V) as [q [Q Fit]].
  assert (Eq : q=l).
  { destruct Q as [s [sym [S [K [h H]]]]].
    pose proof (slotOf_symbol _ _ _ _ K) as E. cbn in E. subst s.
    assert (sym=decl) by congruence. subst sym.
    unfold shapeOf in L. apply layoutOf_sound in L.
    eapply unique_layout; [exact (proj1 (proj1 W))|exact H|exact L]. }
  subst q. split; [exact Q|]. split.
  - apply comb_written_not_flops. eapply comb_process_written; eassumption.
  - split; [|exact Fit].
    destruct (comb_body_writable _ _ _ _ W M I) as [sym [S R]].
    eapply comb_writable_not_input; eassumption.
Qed.

Theorem comb_child_input_root_target d clocks id p l :
  StaticValid d -> WFPort d id p -> port_direction p = PortInput ->
  port_owner p <> rootInstance d -> shapeOf d (port_type p) = Some l ->
  SlotLayout d (port_owner p) (InstanceSlot (port_internal p)) l /\
  ~ FlopsKey d (port_owner p) (port_internal p) /\
  ~ InputKey d clocks (port_owner p) (port_internal p).
Proof.
  intros [W _] [_ [decl [D [Owner [Role Same]]]]] Dir Child Shape.
  rewrite Dir in Role.
  apply (lookup_spec symbol_id_eq_dec _ _ _ (proj1 (proj2 (proj2 (proj1 W))))) in D.
  assert (L : AtLayout d (symbol_type decl) l).
  { destruct Same as [h [k [q [A B]]]]. unfold shapeOf in Shape.
    apply layoutOf_sound in Shape.
    assert (E : q = l) by (eapply unique_layout;
      [exact (proj1 (proj1 W))|exact A|exact Shape]).
    subst. now exists k. }
  split.
  - exists (port_internal p),decl. split; [exact D|]. split; [|exact L].
    unfold slotOf. rewrite Role,Owner.
    destruct (instance_id_eq_dec (port_owner p) (port_owner p)); congruence.
  - split.
    + intros [_ [_ [other [E [_ [_ R]]]]]].
      assert (other=decl) by congruence. subst other. destruct R; congruence.
    + intros [E _]. exact (Child E).
Qed.

Corollary comb_extract_whole_root d clocks id p span path after decl l v :
  StaticValid d -> In (id,p) (process_table d) -> combProcess p = true ->
  In span (bodyWrites d false p) -> EnvFits d (process_owner p) after ->
  table_lookup symbol_id_eq_dec (storage span) (symbol_table d) = Some decl ->
  shapeOf d (symbol_type decl) = Some l ->
  low span = 0%N -> high span = sizeOf l ->
  extractSpan d path after span =
    Done [scoped path (RootAt l (InstanceSlot (storage span))) v] ->
  SlotLayout d (process_owner p) (InstanceSlot (storage span)) l /\
  ~ FlopsKey d (process_owner p) (storage span) /\
  ~ InputKey d clocks (process_owner p) (storage span) /\ ValueFits l v.
Proof.
  intros Valid M C I F D L Lo Hi E.
  unfold extractSpan in E. rewrite D in E. cbn [require next] in E.
  rewrite L in E. cbn [require next] in E.
  destruct (lookup after (InstanceSlot (storage span))) as [value|] eqn:V;
    [|discriminate].
  rewrite Lo,Hi,N.eqb_refl in E. cbn in E.
  rewrite N.eqb_refl in E. injection E as E. subst value.
  eapply comb_process_whole_target; eassumption.
Qed.

Corollary comb_continuous_successful_root d clocks owner h env entity c shape l s v :
  StaticValid d -> In (entity,c) (continuousItems d) ->
  WFTarget d (InstanceOwner owner) (continuous_target c) shape ->
  captureContinuous d owner h env c = Done (RootAt l (InstanceSlot s),v) ->
  SlotLayout d owner (InstanceSlot s) l /\
  ~ FlopsKey d owner s /\ ~ InputKey d clocks owner s /\ ValueFits l v.
Proof.
  intros Valid M T E. unfold captureContinuous in E.
  apply next_done in E. destruct E as [a [R E]].
  apply next_done in E. destruct E as [value [V E]].
  apply next_done in E. destruct E as [after [S E]]. injection E as A B.
  subst a value.
  destruct (comb_continuous_root_target d clocks owner h env entity c shape l s Valid M T R)
    as [L [F I]]. repeat split; auto. eapply comb_store_root_fits; exact S.
Qed.
