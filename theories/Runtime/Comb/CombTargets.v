From Stdlib Require Import List Bool Lia.
From Cyclith.Activation.Exec Require Import HMap Operands Region.
From Cyclith.Activation.Spec Require Import Storage Address.
Require Import Cyclith.Check.Check.
From Cyclith.Runtime Require Import Comb.ConcreteCombBase
  Core.State Trace.TargetSpan Trace.TraceSites.
From Cyclith.Activation.Proofs Require Import StorageLaws Operands RegionLaws.
Import ListNotations.

(* These facts deliberately use actual table/footprint membership, rather than
   membership in the runtime driver enumerator. *)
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
    cbn in S. injection S as S. rewrite S. apply writeAtom_writePath in W. eapply IH; eassumption.
  - intros W a span I E. apply in_map_iff in I. destruct I as [b [<- I]].
    pose proof (comb_narrow_storage b None [] (fun _ => locateField d fi)) as S.
    rewrite E in S. destruct (baseSpan b) as [s|] eqn:B; [|discriminate].
    cbn in S. injection S as S. rewrite S. apply writeAtom_writePath in W. eapply IH; eassumption.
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

Lemma comb_target_in_writable d env o target : WritePath d o target ->
  forall a span, In a (targetsIn d env target) -> baseSpan a = Some span ->
  exists decl, In (storage span,decl) (symbol_table d) /\ Writable (value_role decl).
Proof.
  induction target as [ann i|ann target IH sel|ann target IH fi|ann ts IH| |t IH ts J]
    using LValue_mut with (P0 := fun ts => WritePaths d o ts ->
      forall a span, In a (targetListIn d env ts) -> baseSpan a = Some span ->
      exists decl, In (storage span,decl) (symbol_table d) /\ Writable (value_role decl)).
  - intros [decl [D [_ W]]] a span [<-|[]] E.
    cbn [baseSpan] in E. injection E as <-. exists decl. exact (conj D W).
  - intros W a span I E. apply in_map_iff in I. destruct I as [b [<- I]].
    assert (S : option_map storage (baseSpan
      (selectAccessIn d env b (exprType (targetView target)) sel (selectionReadsIn d env sel))) =
      option_map storage (baseSpan b)).
    { unfold selectAccessIn. apply comb_narrow_storage. }
    rewrite E in S. destruct (baseSpan b) as [s|] eqn:B; [|discriminate].
    cbn in S. injection S as S. rewrite S. apply writeAtom_writePath in W. eapply IH; eassumption.
  - intros W a span I E. apply in_map_iff in I. destruct I as [b [<- I]].
    pose proof (comb_narrow_storage b None [] (fun _ => locateField d fi)) as S.
    rewrite E in S. destruct (baseSpan b) as [s|] eqn:B; [|discriminate].
    cbn in S. injection S as S. rewrite S. apply writeAtom_writePath in W. eapply IH; eassumption.
  - exact IH.
  - intros _ a span [].
  - intros [W V] a span I E. apply in_app_iff in I.
    destruct I; [eapply IH|eapply J]; eassumption.
Qed.

Lemma comb_writes_in_writable d env o target span :
  WritePath d o target -> In span (writesIn d env target) ->
  exists decl, In (storage span,decl) (symbol_table d) /\ Writable (value_role decl).
Proof.
  intros W I. apply in_flat_map in I. destruct I as [a [I M]].
  destruct (baseSpan a) as [s|] eqn:S; [|contradiction].
  destruct (shared d (storage s)); [|contradiction].
  destruct M as [<-|[]]. eapply comb_target_in_writable; eassumption.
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

Lemma comb_body_writable d id p span : WF d ->
  In (id,p) (process_table d) -> In span (bodyWrites d false p) ->
  exists decl, In (storage span,decl) (symbol_table d) /\ Writable (value_role decl).
Proof.
  intros W M I. unfold bodyWrites in I. apply in_flat_map in I.
  destruct I as [[site es] [S I]].
  pose proof (trace_context_site_origin d p site es S) as Origin.
  apply in_flat_map in I. destruct I as [env [E I]].
  destruct site as [x|kind target]; [contradiction|].
  assert (WStmt : WFStmt d (InstanceOwner (process_owner p)) (process_scope p) (process_body p)).
  { destruct W as [_ [_ [_ [_ [_ [_ [_ [_ [_ [P _]]]]]]]]]].
    rewrite Forall_forall in P. exact (proj2 (proj2 (proj2 (proj2 (proj2 (P (id,p) M)))))). }
  destruct (wf_store_site _ _ _ _ WStmt _ _ Origin) as [shape T].
  assert (Path : WritePath (footprintDesign d (process_owner p))
      (InstanceOwner (process_owner p)) target).
  { exact (proj1 T). }
  destruct kind; eapply (comb_writes_in_writable (footprintDesign d (process_owner p)) env);
    [exact Path|exact I|exact Path|exact I].
Qed.
