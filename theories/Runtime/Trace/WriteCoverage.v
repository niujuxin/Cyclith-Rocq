From Stdlib Require Import List Bool Lia NArith ZArith.
Require Import Cyclith.Check.Check.
From Cyclith.Activation.Exec Require Import
  HMap Value Operands Operators Region Prepare Invoke.
From Cyclith.Activation.Spec Require Import
  Storage Operands Operators Address.
From Cyclith.Activation.Proofs Require Import
  Operands RegionLaws.
From Cyclith.Activation.Masked Require Import
  Storage Eval Address Assignment Control Statement.
From Cyclith.Runtime Require Import
  Trace.DriverRegions Trace.LayoutBounds Trace.SelectBounds
  Trace.TargetSpan Trace.PlacementCover Trace.TraceSites Trace.SelectorConstancy.
Require Import Cyclith.Runtime.Trace.FootprintRoot.
Require Import Cyclith.Runtime.Trace.StatementView.
Require Import Cyclith.Runtime.Trace.ContextPlannerSoundness.
Import ListNotations.

(* ---- 1. Strict shared-address predicate (all leaves are InstanceSlot) ---- *)

Fixpoint allSharedAddr (a : Address) : bool :=
  match a with
  | RootAt _ (InstanceSlot _) => true
  | RootAt _ (LocalSlot _) => false
  | Within _ b _ => allSharedAddr b
  | Joined _ aa => allSharedAddrs aa
  end
with allSharedAddrs (aa : Addresses) : bool :=
  match aa with
  | NoMore => true
  | More a tail => allSharedAddr a && allSharedAddrs tail
  end.

Lemma traceSegment_allShared_no_local a path lo n s :
  traceSegment a path lo n = Some s ->
  allSharedAddr a = true ->
  ~ exists i, slot (leaf s) = LocalSlot i.
Proof.
  revert path lo n s.
  induction a as [l [k|k]|l b IH u|l aa];
    intros path lo n s T H; cbn [traceSegment allSharedAddr] in T, H;
    try discriminate.
  - injection T as <-. cbn [leaf slot]. intros [i E]. discriminate.
  - destruct u as [off w|idx|idx cnt].
    + exact (IH _ _ _ _ T H).
    + exact (IH _ _ _ _ T H).
    + destruct path as [|j rest]; [discriminate|].
      destruct (Nat.ltb j cnt); [exact (IH _ _ _ _ T H)|discriminate].
Qed.

Fixpoint segments_allShared_no_local a {struct a} :
  forall ss, segments a = Done ss ->
  allSharedAddr a = true ->
  forall s, In s ss -> ~ exists i, slot (leaf s) = LocalSlot i
with segmentsAll_allShared_no_local aa {struct aa} :
  forall ss, segmentsAll aa = Done ss ->
  allSharedAddrs aa = true ->
  forall s, In s ss -> ~ exists i, slot (leaf s) = LocalSlot i.
Proof.
  - intros ss S H s InS. destruct a as [l k|l b u|l aa]; cbn [segments] in S.
    + unfold singleSegment in S. destruct (addressLayout (RootAt l k)); try discriminate.
      apply next_done in S as [s0 [T [= <-]]]. apply require_done in T.
      destruct InS as [<-|[]]. exact (traceSegment_allShared_no_local _ _ _ _ _ T H).
    + unfold singleSegment in S. destruct (addressLayout (Within l b u)); try discriminate.
      apply next_done in S as [s0 [T [= <-]]]. apply require_done in T.
      destruct InS as [<-|[]]. exact (traceSegment_allShared_no_local _ _ _ _ _ T H).
    + exact (segmentsAll_allShared_no_local aa ss S H s InS).
  - intros ss S H s InS. destruct aa as [|a tail]; cbn [segmentsAll allSharedAddrs] in S, H.
    + injection S as <-. contradiction.
    + apply andb_true_iff in H as [Ha Ht].
      apply next_done in S as [hs [Hs S]]. apply next_done in S as [ts [Ts [= <-]]].
      apply in_app_or in InS as [InH|InT].
      * exact (segments_allShared_no_local a hs Hs Ha s InH).
      * exact (segmentsAll_allShared_no_local tail ts Ts Ht s InT).
Qed.

Lemma splitPacked_regions_in x ss top ws :
  splitPacked x ss top = Done ws ->
  forall w, In w ws -> In (region w) ss.
Proof.
  revert top ws. induction ss as [|h tail IH]; intros top ws S w InW; cbn [splitPacked] in S.
  - destruct (Z.eqb top 0); [injection S as <-; contradiction|discriminate].
  - apply next_done in S as [y [_ S]]. apply next_done in S as [rest [R [= <-]]].
    destruct InW as [<-|InR]; [now left|right; exact (IH _ _ R w InR)].
Qed.

Lemma collect_in {A B} (f : A -> Result B) xs ys y :
  collect f xs = Done ys -> In y ys -> exists x, In x xs /\ f x = Done y.
Proof.
  revert ys. induction xs as [|x xs IH]; intros ys C InY; cbn [collect] in C.
  - injection C as <-. contradiction.
  - apply next_done in C as [b [Fb C]]. apply next_done in C as [bs [Cs [= <-]]].
    destruct InY as [<-|InB].
    + exists x. split; [now left|exact Fb].
    + destruct (IH bs Cs InB) as [x0 [Ix0 Fx0]]. exists x0. split; [now right|exact Fx0].
Qed.

Lemma prepare_allShared_no_local a v pieces :
  prepare a v = Done pieces ->
  allSharedAddr a = true ->
  forall p, In p pieces -> ~ exists i, slot (leaf (region p)) = LocalSlot i.
Proof.
  unfold prepare. intros P H p InP.
  destruct (conforms (addressLayout a) v); [|discriminate].
  apply next_done in P as [ws [W P]].
  destruct (separateb (map region ws)); [|discriminate].
  injection P as <-. destruct v as [x|xs].
  - apply next_done in W as [ss [Ss Sp]].
    exact (segments_allShared_no_local a ss Ss H (region p)
      (splitPacked_regions_in x ss _ ws Sp p InP)).
  - destruct (collect_in _ _ _ _ W InP) as [entry [_ Ap]].
    unfold arrayPiece in Ap. apply next_done in Ap as [seg [Ts [= <-]]].
    apply require_done in Ts.
    exact (traceSegment_allShared_no_local _ _ _ _ _ Ts H).
Qed.

Theorem allSharedAddr_no_local a v key bit :
  allSharedAddr a = true ->
  WriteTarget (a, v) key bit ->
  ~ exists i, slot key = LocalSlot i.
Proof.
  destruct a as [l [k|k]|l b u|l aa]; cbn [allSharedAddr WriteTarget fst snd];
    intros H W; try discriminate.
  - destruct W as [Sk _]. rewrite Sk. intros [i E]. discriminate.
  - destruct W as [pieces [p [P [InP [<- _]]]]].
    exact (prepare_allShared_no_local (Within l b u) v pieces P H p InP).
  - destruct W as [pieces [p [P [InP [<- _]]]]].
    exact (prepare_allShared_no_local (Joined l aa) v pieces P H p InP).
Qed.

(* ---- 2. Lane coverage from masked target resolution ---- *)

Definition CoveredLane d xs key bit := exists s, In s xs /\ SpanLane d s key bit.
Definition DestinationLane d ids xs key bit :=
  LocalDestination d ids (slot key) \/ CoveredLane d xs key bit.

Definition focusWrites d (xs : list Access) :=
  flat_map (fun a => match baseSpan a with
    | Some s => if shared d (storage s) then [s] else []
    | None => [] end) xs.

Lemma focus_hit_lane d ids xs key bit n :
  TargetHit d ids xs key bit n ->
  DestinationLane d ids (focusWrites d xs) key bit.
Proof.
  intros [L|[a [M [s [off [S [H [K [C [B _]]]]]]]]]]; [now left|].
  right. exists s. split; [|split; [exact K|now exists off]].
  unfold focusWrites. apply in_flat_map. exists a. split; [exact M|].
  rewrite S,H. now left.
Qed.

Section ProbedCoverage.
Context (d : TypedDesign) (owner : InstanceId) (h : nat) (env : PartialEnv).
Context (probe : TypeId -> Selection -> Result Region)
  (extra : Selection -> list Span).
Let run := statementBody (runStmtPartial d owner h).
Context (bound : forall l shape addr,
  WFTarget d (InstanceOwner owner) l shape ->
  resolvePartialTarget d owner run env l = Done addr ->
  TraceBound d (destinations l) (probedTargets d probe extra l) addr).

Lemma probed_resolved_good key bit (P : Prop) l : forall shape addr,
  WFTarget d (InstanceOwner owner) l shape ->
  resolvePartialTarget d owner run env l = Done addr ->
  (DestinationLane d (destinations l)
    (focusWrites d (probedTargets d probe extra l)) key bit -> P) ->
  GoodAddress key bit (fun _ _ _ => P) addr.
Proof.
  induction l as [ann i|ann l IH sel|ann l IH fi|ann ls IH| |l IH ls J]
      using LValue_mut with (P0 := fun ls => forall width aa,
        WritePaths d (InstanceOwner owner) ls -> SeqWidth d (targetViews ls) width ->
        resolvePartialTargets d owner run env ls = Done aa ->
        (DestinationLane d (destinationList ls)
          (focusWrites d (probedTargetList d probe extra ls)) key bit -> P) ->
        GoodAddresses key bit (fun _ _ _ => P) P aa).
  5: { intros width aa _ _ [= <-] _. exact I. }
  5: { intros width aa [A B] [q [n [T [U _]]]] R H.
       cbn [resolvePartialTargets] in R. apply next_done in R. destruct R as [a [E R]].
       apply next_done in R. destruct R as [tail [F [= <-]]].
       cbn [GoodAddresses].
       cbn [destinationList probedTargetList] in H.
       unfold DestinationLane, CoveredLane, focusWrites in H.
       rewrite flat_map_app in H.
       split; [split; [eapply (IH (Packed q) a (conj A T) E)|tauto]|eapply (J n tail B U F)].
       all: intros [[i [decl [K [M Rest]]]]|[s [M S]]]; apply H;
         [left; exists i,decl; rewrite in_app_iff; tauto|right; exists s; rewrite in_app_iff; tauto]. }
  all: intros shape addr T R H; pose proof (bound _ _ _ T R) as B;
    assert (C : TraceCover key bit (fun _ _ _ => P) addr) by
      (intros path lo w seg D G [n L]; apply H; eapply focus_hit_lane; eapply B; eassumption);
    cbn [resolvePartialTarget] in R; apply next_done in R; destruct R as [layout [_ R]];
    repeat (apply next_done in R; destruct R as [? [? R]]); injection R as <-;
    (split; [exact C|try exact I]).
  destruct shape as [p|]; [|now destruct T as [_ [_ []]]].
  destruct T as [A [_ [width [U _]]]]. eapply IH; eassumption.
Qed.

Theorem probed_resolved_target_covered l shape addr value key bit :
  WFTarget d (InstanceOwner owner) l shape ->
  resolvePartialTarget d owner run env l = Done addr ->
  WriteTarget (addr,value) key bit ->
  DestinationLane d (destinations l)
    (focusWrites d (probedTargets d probe extra l)) key bit.
Proof.
  intros T R H.
  pose proof (probed_resolved_good key bit _ l shape addr T R (fun x => x)) as G.
  destruct addr as [layout k| |].
  - destruct H as [K [n N]]. apply (focus_hit_lane _ _ _ _ _ n).
    eapply (bound _ _ _ T R (positions key) bit 1%positive
      (Build_Segment key bit 1%positive) key bit n).
    + cbn [Traces]. destruct key; cbn in *. now subst.
    + unfold Covers, bitLimit. cbn. split; [reflexivity|lia].
    + cbn [startBit addressLayout]. now rewrite Z.sub_diag,Z.add_0_l.
  - destruct H as [pieces [p [A [I C]]]].
    exact (prepare_cover _ _ _ _ _ _ _ G A I C).
  - destruct H as [pieces [p [A [I C]]]].
    exact (prepare_cover _ _ _ _ _ _ _ G A I C).
Qed.
End ProbedCoverage.

Lemma targetsIn_contextual d context l :
  targetsIn d context l =
    contextualTargets d (ne_head (design_roots d))
      (List.length (function_table d) + 32)%nat context
      (selectionReadsIn d context) l.
Proof.
  unfold contextualTargets.
  induction l as [a i|a l IH s|a l IH fi|a ls IH| |l IH ls J]
    using LValue_mut with (P0 := fun ls =>
      targetListIn d context ls =
      probedTargetList d
        (contextualSegment d (ne_head (design_roots d))
          (List.length (function_table d) + 32)%nat context)
        (selectionReadsIn d context) ls);
    cbn [targetsIn targetListIn probedTargets probedTargetList].
  - reflexivity.
  - rewrite IH. unfold selectAccessIn, contextualSegment. reflexivity.
  - now rewrite IH.
  - exact IH.
  - reflexivity.
  - change (targetsIn d context l ++ targetListIn d context ls =
      probedTargets d (contextualSegment d (ne_head (design_roots d))
        (List.length (function_table d) + 32)%nat context)
        (selectionReadsIn d context) l ++
      probedTargetList d (contextualSegment d (ne_head (design_roots d))
        (List.length (function_table d) + 32)%nat context)
        (selectionReadsIn d context) ls).
    now rewrite IH,J.
Qed.

Lemma writesIn_contextual d context l :
  writesIn d context l = focusWrites d
    (contextualTargets d (ne_head (design_roots d))
      (List.length (function_table d) + 32)%nat context
      (selectionReadsIn d context) l).
Proof. unfold writesIn, focusWrites. now rewrite targetsIn_contextual. Qed.

Lemma fp_probed_targets d j probe extra l :
  probedTargets (footprintDesign d j) probe extra l = probedTargets d probe extra l.
Proof.
  induction l as [a i|a l IH s|a l IH fi|a ls IH| |l IH ls J]
    using LValue_mut with (P0 := fun ls =>
    probedTargetList (footprintDesign d j) probe extra ls = probedTargetList d probe extra ls);
    cbn [probedTargets probedTargetList]; rewrite ?IH, ?J;
    try reflexivity.
Qed.

Lemma fp_focus_writes d j xs :
  focusWrites (footprintDesign d j) xs = focusWrites d xs.
Proof. reflexivity. Qed.

Theorem masked_resolved_target_covered_process d (W : WF d) owner h (env : PartialEnv) context
    l shape addr value key bit :
  PartialContextExtends context env ->
  WFTarget d (InstanceOwner owner) l shape ->
  resolvePartialTarget d owner (statementBody (runStmtPartial d owner h)) env l = Done addr ->
  WriteTarget (addr,value) key bit ->
  DestinationLane d (destinations l)
    (writesIn (footprintDesign d owner) context l) key bit.
Proof.
  intros Ext T R A. rewrite writesIn_contextual.
  unfold contextualTargets. rewrite fp_probed_targets, fp_focus_writes.
  eapply probed_resolved_target_covered; [|exact T|exact R|exact A].
  intros x layout target F E.
  eapply (probed_target_trace_bound d W
    (fun t z => shape_complete d t z W)
    (fun t base s out o r e w u => select_bounds dimension_bound d t base s out o r e w u W)
    (fun t q fi p off len => member_bound d t q fi p off len W)
    owner h env (InstanceOwner owner)); [|exact F|exact E].
  intros t s w u v U D Q.
  unfold contextualSegment in Q. cbn [design_roots ne_head function_table] in Q.
  rewrite fp_shapeOf in Q.
  apply next_done in Q. destruct Q as [lay [L Q]].
  apply next_done in Q. destruct Q as [win [V Q]].
  rewrite fp_windowAt in V. rewrite fp_locate in Q.
  pose proof (masked_contextual_window_unique d owner
    (List.length (function_table d) + 32)%nat h context env s win w Ext V U) as ->.
  rewrite L in D. cbn [next require] in D. congruence.
Qed.

Lemma hit_lane d l key bit n :
  TargetHit d (destinations l) (targets d l) key bit n ->
  DestinationLane d (destinations l) (writes d l) key bit.
Proof.
  intros [L|[a [M [s [off [S [H [K [C [B _]]]]]]]]]]; [now left|].
  right. exists s. split; [|split; [exact K|now exists off]].
  unfold writes. apply in_flat_map. exists a. split; [exact M|]. rewrite S,H. now left.
Qed.

Section StaticCoverage.
Context (d : TypedDesign) (W : WF d).
Context (owner : InstanceId) (h : nat) (env : PartialEnv).
Let run := statementBody (runStmtPartial d owner h).

Lemma trace_target_masked l shape addr :
  WFTarget d (InstanceOwner owner) l shape ->
  resolvePartialTarget d owner run env l = Done addr ->
  TraceBound d (destinations l) (targets d l) addr.
Proof.
  apply (target_trace_bound d W (fun t z => shape_complete d t z W)
    (fun o' h' e' s w w' => masked_static_window_unique d o' h' e' s w w' W)
    (fun t base s out o r e w u => select_bounds dimension_bound d t base s out o r e w u W)
    (fun t q fi p off n => member_bound d t q fi p off n W) owner h env (InstanceOwner owner)).
Qed.

Lemma masked_resolved_good key bit (P : Prop) l : forall shape addr,
  WFTarget d (InstanceOwner owner) l shape ->
  resolvePartialTarget d owner run env l = Done addr ->
  (DestinationLane d (destinations l) (writes d l) key bit -> P) ->
  GoodAddress key bit (fun _ _ _ => P) addr.
Proof.
  induction l as [ann i|ann l IH sel|ann l IH fi|ann ls IH| |l IH ls J]
      using LValue_mut with (P0 := fun ls => forall width aa,
        WritePaths d (InstanceOwner owner) ls -> SeqWidth d (targetViews ls) width ->
        resolvePartialTargets d owner run env ls = Done aa ->
        (DestinationLane d (destinationList ls)
          (flat_map (fun a => match baseSpan a with Some s => if shared d (storage s) then [s] else []
                               | None => [] end) (targetList d ls)) key bit -> P) ->
        GoodAddresses key bit (fun _ _ _ => P) P aa).
  5: { intros width aa _ _ [= <-] _. exact I. }
  5: { intros width aa [A B] [q [n [T [U _]]]] R H.
       cbn [resolvePartialTargets] in R. apply next_done in R. destruct R as [a [E R]].
       apply next_done in R. destruct R as [tail [F [= <-]]].
       cbn [GoodAddresses]. cbn [destinationList targetList] in H. rewrite flat_map_app in H.
       split; [split; [eapply (IH (Packed q) a (conj A T) E)|tauto]|eapply (J n tail B U F)].
       all: intros [[i [decl [K [M Rest]]]]|[s [M S]]]; apply H;
         [left; exists i,decl; rewrite in_app_iff; tauto|right; exists s; rewrite in_app_iff; tauto]. }
  all: intros shape addr T R H; pose proof (trace_target_masked _ _ _ T R) as B;
    assert (C : TraceCover key bit (fun _ _ _ => P) addr) by
      (intros path lo w seg D G [n L]; apply H; eapply hit_lane; eapply B; eassumption);
    cbn [resolvePartialTarget] in R; apply next_done in R; destruct R as [layout [_ R]];
    repeat (apply next_done in R; destruct R as [? [? R]]); injection R as <-;
    (split; [exact C|try exact I]).
  destruct shape as [p|]; [|now destruct T as [_ [_ []]]].
  destruct T as [A [_ [width [U _]]]]. eapply IH; eassumption.
Qed.

Theorem masked_resolved_target_covered l shape addr value key bit :
  WFTarget d (InstanceOwner owner) l shape ->
  resolvePartialTarget d owner run env l = Done addr ->
  WriteTarget (addr,value) key bit ->
  DestinationLane d (destinations l) (writes d l) key bit.
Proof.
  intros T R H. pose proof (masked_resolved_good key bit _ l shape addr T R (fun x => x)) as G.
  destruct addr as [layout k| |].
  - destruct H as [K [n N]]. apply (hit_lane _ _ _ _ n).
    eapply (trace_target_masked _ _ _ T R (positions key) bit 1%positive
      (Build_Segment key bit 1%positive) key bit n).
    + cbn [Traces]. destruct key; cbn in *. now subst.
    + unfold Covers, bitLimit. cbn. split; [reflexivity|lia].
    + cbn [startBit addressLayout]. now rewrite Z.sub_diag,Z.add_0_l.
  - destruct H as [pieces [p [A [I C]]]].
    exact (prepare_cover _ _ _ _ _ _ _ G A I C).
  - destruct H as [pieces [p [A [I C]]]].
    exact (prepare_cover _ _ _ _ _ _ _ G A I C).
Qed.
End StaticCoverage.

(* ---- 3. Direct write-origin extraction from MaskedStatementEntry & runStmtPartial ---- *)

Local Lemma choosePartial_in d owner run e sel q xs fb found ch :
  choosePartial d owner run e sel q xs fb found = Done (Some ch) ->
  found = Some ch \/ fb = Some ch \/ exists t, In (t, ch) xs.
Proof.
  revert found. induction xs as [|[t s] rest IH]; intros found H; cbn [choosePartial] in H.
  - destruct found as [s0|]; [left; congruence|].
    destruct fb as [s0|]; [right; left; congruence|].
    destruct (totalChoice q); discriminate.
  - apply next_done in H as [b [_ H]].
    destruct b.
    + destruct (exclusive q).
      * destruct found as [s0|]; [discriminate|].
        destruct (IH (Some s) H) as [E | [E | [t' InT]]].
        -- injection E as <-. right; right. exists t. now left.
        -- right; left; exact E.
        -- right; right. exists t'. now right.
      * injection H as <-. right; right. exists t. now left.
    + destruct (IH found H) as [E | [E | [t' InT]]].
      * left; exact E.
      * right; left; exact E.
      * right; right. exists t'. now right.
Qed.

Local Definition WritesFrom d owner (P : Site -> PartialEnv -> Prop) (bs ns : Writes) : Prop :=
  (forall a v, In (a, v) bs -> exists l n actual,
     P (Store Blocking l) actual /\
     resolvePartialTarget d owner (statementBody (runStmtPartial d owner n)) actual l = Done a) /\
  (forall a v, In (a, v) ns -> exists l n actual,
     P (Store Nonblocking l) actual /\
     resolvePartialTarget d owner (statementBody (runStmtPartial d owner n)) actual l = Done a).

Local Lemma writes_from_empty d owner P : WritesFrom d owner P [] [].
Proof. split; intros a v []. Qed.

Local Lemma writes_from_app d owner P b1 n1 b2 n2 :
  WritesFrom d owner P b1 n1 ->
  WritesFrom d owner P b2 n2 ->
  WritesFrom d owner P (b1 ++ b2) (n1 ++ n2).
Proof.
  intros [B1 N1] [B2 N2]. split; intros a v H; apply in_app_or in H as [H1|H2];
    [exact (B1 a v H1) | exact (B2 a v H2) | exact (N1 a v H1) | exact (N2 a v H2)].
Qed.

Theorem masked_statement_entry_writes d owner P h :
  forall s pe res bs ns,
    MaskedStatementEntry d owner P h s pe ->
    runStmtPartial d owner h s pe = Done (res, (bs, ns)) ->
    WritesFrom d owner P bs ns.
Proof.
  induction h as [|n IH]; intros s pe res bs ns Entry Run; [discriminate|].
  cbn [MaskedStatementEntry] in Entry. destruct Entry as [_ Entry].
  assert (Hseq : forall xs pe0 res0 bs0 ns0,
    MaskedSeqEntry (runStmtPartial d owner n) (MaskedStatementEntry d owner P n) xs pe0 ->
    runSeq (runStmtPartial d owner n) xs pe0 = Done (res0, (bs0, ns0)) ->
    WritesFrom d owner P bs0 ns0).
  { induction xs as [|hd tl IHxs]; intros pe0 res0 bs0 ns0 S0 R0; cbn [runSeq] in R0.
    - injection R0 as _ <- <-. apply writes_from_empty.
    - unfold followedBy in R0. apply next_done in R0 as [[r1 [b1 n1]] [R1 R0]]. cbn [fst snd] in R0.
      pose proof (S0 hd tl pe0 (masked_seq_prefix_here _ _ _)) as Ehd.
      pose proof (IH hd pe0 r1 b1 n1 Ehd R1) as W1.
      destruct r1 as [v1|m1].
      + injection R0 as _ <- <-. exact W1.
      + apply next_done in R0 as [[r2 [b2 n2]] [R2 [= _ <- <-]]]. cbn [fst snd] in R2.
        apply writes_from_app; [exact W1|].
        apply (IHxs m1 r2 b2 n2); [|exact R2].
        intros s' tl' cur' Pref. apply (S0 s' tl' cur').
        assert (Hprepend : forall a b c d0,
          MaskedSeqPrefix (runStmtPartial d owner n) a b c d0 ->
          forall h0, runStmtPartial d owner n h0 pe0 = Done (PFellThrough b, (b1, n1)) ->
          MaskedSeqPrefix (runStmtPartial d owner n) (SCons h0 a) pe0 c d0).
        { clear. intros a b c d0 P0.
          induction P0 as [xs' pe'|xs' pe' s0 tl0 cur0 aft0 b0 n0 P0' IHP St].
          - intros h0 Rh. eapply masked_seq_prefix_step; [apply masked_seq_prefix_here|exact Rh].
          - intros h0 Rh. eapply masked_seq_prefix_step; [exact (IHP h0 Rh)|exact St]. }
        exact (Hprepend tl m1 (SCons s' tl') cur' Pref hd R1). }
  assert (Hiter : forall test body k j pe0 res0 bs0 ns0,
    (forall j' cur', MaskedLoopPrefix test body j pe0 j' cur' ->
       forall start, test j' cur' = Done (Some start) ->
       forall r' b' n', body start = Done (r', (b', n')) -> WritesFrom d owner P b' n') ->
    iterate test body k j pe0 = Done (res0, (bs0, ns0)) ->
    WritesFrom d owner P bs0 ns0).
  { intros test body k. induction k as [|k' IHk]; intros j pe0 res0 bs0 ns0 Hb R0;
      cbn [iterate] in R0.
    - apply next_done in R0 as [[st|] [_ R0]]; [discriminate|].
      injection R0 as _ <- <-. apply writes_from_empty.
    - apply next_done in R0 as [[st|] [Rt R0]]; [|injection R0 as _ <- <-; apply writes_from_empty].
      unfold followedBy in R0. apply next_done in R0 as [[r1 [b1 n1]] [R1 R0]]. cbn [fst snd] in R0.
      pose proof (Hb j pe0 (masked_loop_prefix_here _ _ _ _) st Rt r1 b1 n1 R1) as W1.
      destruct r1 as [v1|m1].
      + injection R0 as _ <- <-. exact W1.
      + apply next_done in R0 as [[r2 [b2 n2]] [R2 [= _ <- <-]]]. cbn [fst snd] in R2.
        apply writes_from_app; [exact W1|].
        apply (IHk (N.succ j) m1 r2 b2 n2); [|exact R2].
        intros j' cur' Pref. apply Hb.
        assert (Hprepend : forall j0 p0 j1 p1,
          MaskedLoopPrefix test body j0 p0 j1 p1 ->
          forall jp pp st0 b0 n0,
            j0 = N.succ jp ->
            test jp pp = Done (Some st0) ->
            body st0 = Done (PFellThrough p0, (b0, n0)) ->
            MaskedLoopPrefix test body jp pp j1 p1).
        { clear. intros j0 p0 j1 p1 P0.
          induction P0 as [ja pa|ja pa jb cb sb ab bb nb P0' IHP S1 S2].
          - intros jp pp st0 b0 n0 -> T1 B1.
            eapply masked_loop_prefix_step; [apply masked_loop_prefix_here|exact T1|exact B1].
          - intros jp pp st0 b0 n0 Ej T1 B1.
            eapply masked_loop_prefix_step; [exact (IHP jp pp st0 b0 n0 Ej T1 B1)|exact S1|exact S2]. }
        exact (Hprepend (N.succ j) m1 j' cur' Pref j pe0 st b1 n1 eq_refl Rt R1). }
  assert (Hbranch : forall sel q cs res0 bs0 ns0,
    MaskedChoiceEntry P (MaskedStatementEntry d owner P n) cs pe ->
    branch d owner (statementBody (runStmtPartial d owner n)) (runStmtPartial d owner n) sel q cs pe =
      Done (res0, (bs0, ns0)) ->
    WritesFrom d owner P bs0 ns0).
  { intros sel q cs res0 bs0 ns0 [Arms Fb] R0. unfold branch in R0.
    apply next_done in R0 as [[ch|] [Rc R0]]; [|injection R0 as _ <- <-; apply writes_from_empty].
    destruct (choosePartial_in _ _ _ _ _ _ _ _ _ _ Rc) as [Bad|[Def|[t InT]]]; [discriminate| |].
    - rewrite Def in Fb. exact (IH ch pe res0 bs0 ns0 Fb R0).
    - rewrite Forall_forall in Arms. exact (IH ch pe res0 bs0 ns0 (proj2 (Arms (t, ch) InT)) R0). }
  assert (Hissue : forall stmt kind res0 bs0 ns0,
    (match stmt with
     | SAssign a => In (Store (assignment_kind a) (assignment_target a)) (sites stmt) /\ kind = assignment_kind a
     | SIncDec _ target _ _ _ => In (Store Blocking target) (sites stmt) /\ kind = Blocking
     | _ => False end) ->
    (forall site, In site (sites stmt) -> P site pe) ->
    issueWrite d owner (statementBody (runStmtPartial d owner n)) pe stmt kind = Done (res0, (bs0, ns0)) ->
    WritesFrom d owner P bs0 ns0).
  { intros stmt kind res0 bs0 ns0 Hkind Hsite R0. unfold issueWrite in R0.
    apply next_done in R0 as [[a v] [Cap R0]]. cbn [fst snd] in R0.
    assert (Hres : exists l, P (Store kind l) pe /\
      resolvePartialTarget d owner (statementBody (runStmtPartial d owner n)) pe l = Done a).
    { destruct stmt as [| | |sa|ann0 tgt0 op0 form0 cv0| | | | | |]; try contradiction;
        cbn [capturePartialWrite] in Cap;
        apply next_done in Cap as [a0 [Rt Cap]]; apply next_done in Cap as [v0 [_ [= <- <-]]];
        destruct Hkind as [InS ->]; [exists (assignment_target sa) | exists tgt0];
        exact (conj (Hsite _ InS) Rt). }
    destruct Hres as [l [Hp Rt]].
    destruct kind.
    - apply next_done in R0 as [aft [_ E]]. injection E as _ <- <-.
      split; [|intros ? ? []].
      intros a' v' Hin. destruct (sharedAddress a); [|contradiction].
      destruct Hin as [[= -> ->]|[]]. exists l, n, pe. exact (conj Hp Rt).
    - injection R0 as _ <- <-.
      split; [intros ? ? []|].
      intros a' v' [[= -> ->]|[]]. exists l, n, pe. exact (conj Hp Rt). }
  destruct s as [ann | ann sc nm xs | ann sym init | a | ann target op form conv
    | ann q x yes no | ann mode q x arms
    | ann sc init stop steps loop | ann sc arr dims loop | ann x loop | ann value];
    cbn [MaskedStatementEntry] in Entry;
    cbn [runStmtPartial execute] in Run.
  - unfold skip in Run. injection Run as _ <- <-. apply writes_from_empty.
  - exact (Hseq xs pe res bs ns Entry Run).
  - apply next_done in Run as [aft [_ E]]. unfold skip in E. injection E as _ <- <-. apply writes_from_empty.
  - destruct (rhsFormb a); [|discriminate].
    apply (Hissue (SAssign a) (assignment_kind a) res bs ns); [split; [now left|reflexivity]|exact Entry|exact Run].
  - apply (Hissue (SIncDec ann target op form conv) Blocking res bs ns); [split; [now left|reflexivity]|exact Entry|exact Run].
  - exact (Hbranch None q (branches x yes no) res bs ns Entry Run).
  - apply next_done in Run as [v [_ Run]]. apply next_done in Run as [bits [_ Run]].
    exact (Hbranch (Some (mode, bits)) q (cases arms) res bs ns (proj2 Entry) Run).
  - destruct Entry as [Einit Eloop].
    unfold followedBy in Run. apply next_done in Run as [[r1 [b1 n1]] [R1 Run]]. cbn [fst snd] in Run.
    pose proof (Hseq init pe r1 b1 n1 Einit R1) as W1.
    destruct r1 as [v1|m1].
    + injection Run as _ <- <-. exact W1.
    + apply next_done in Run as [[r2 [b2 n2]] [R2 [= _ <- <-]]]. cbn [fst snd] in R2.
      apply writes_from_app; [exact W1|].
      pose proof (Eloop m1 b1 n1 R1) as Loop.
      eapply Hiter; [|exact R2].
      intros j' cur' Pref start St r' b' n' Rb.
      pose proof (proj2 (Loop j' cur' Pref) start St) as [Ebody Esteps].
      unfold followedBy in Rb. apply next_done in Rb as [[rb [bb nb]] [Rby Rb]]. cbn [fst snd] in Rb.
      pose proof (IH loop start rb bb nb Ebody Rby) as Wb.
      destruct rb as [vb|mb].
      * injection Rb as _ <- <-. exact Wb.
      * apply next_done in Rb as [[rs [bs' ns']] [Rst [= _ <- <-]]]. cbn [fst snd] in Rst.
        apply writes_from_app; [exact Wb|].
        exact (Hseq steps mb rs bs' ns' (Esteps mb bb nb Rby) Rst).
  - eapply Hiter; [|exact Run].
    intros j' cur' Pref start St r' b' n' Rb.
    exact (IH loop start r' b' n' (proj2 (Entry j' cur' Pref) start St) Rb).
  - destruct Entry as [_ Eloop].
    apply next_done in Run as [v [Ev Run]]. apply next_done in Run as [count [Idx Run]].
    eapply Hiter; [|exact Run].
    intros j' cur' Pref start St r' b' n' Rb.
    exact (IH loop start r' b' n' (proj2 (Eloop v count Ev Idx j' cur' Pref) start St) Rb).
  - destruct value as [x|]; [|discriminate].
    apply next_done in Run as [v [_ E]]. injection E as _ <- <-. apply writes_from_empty.
Qed.

(* ---- 4. End-to-end masked write-footprint coverage ---- *)

Lemma wf_process_stmt d id p : WF d -> In (id, p) (process_table d) ->
  WFStmt d (InstanceOwner (process_owner p)) (process_scope p) (process_body p).
Proof.
  intros [_ [_ [_ [_ [_ [_ [_ [_ [_ [P _]]]]]]]]]] I.
  rewrite Forall_forall in P. exact (proj2 (proj2 (proj2 (proj2 (proj2 (P (id, p) I)))))).
Qed.

Lemma masked_contextual_store_coverage d (W : WF d) p k l shape n (env : PartialEnv) a v contexts context :
  WFStmt d (InstanceOwner (process_owner p)) (process_scope p) (process_body p) ->
  In (Store k l, contexts) (processContextSites d p) ->
  In context contexts -> PartialContextExtends context env ->
  WFTarget d (InstanceOwner (process_owner p)) l shape ->
  resolvePartialTarget d (process_owner p)
    (statementBody (runStmtPartial d (process_owner p) n)) env l = Done a ->
  forall key bit, WriteTarget (a, v) key bit ->
    (k = Blocking /\ exists i, slot key = LocalSlot i) \/
    forall blockingOnly, (blockingOnly = true -> k = Blocking) ->
      CoveredLane d (bodyWrites d blockingOnly p) key bit.
Proof.
  intros F S C Ext L R key bit A.
  destruct (masked_resolved_target_covered_process d W (process_owner p) n env context
    l shape a v key bit Ext L R A)
    as [[i [decl [K [M [D Life]]]]]|[span [I Lane]]].
  - left. split; [|now exists i]. destruct k; [reflexivity|].
    pose proof (wf_procedural_site _ _ _ _ F _ _
      (trace_context_site_origin _ _ _ _ S)) as P.
    rewrite Forall_forall in P.
    destruct (P i M) as [other [Row [_ [_ N]]]].
    apply (lookup_spec symbol_id_eq_dec _ _ _ (proj1 (proj2 (proj2 (proj1 W))))) in Row.
    specialize (N eq_refl). congruence.
  - right. intros blockingOnly B. exists span. split; [|exact Lane].
    eapply body_writes_context_site; eassumption.
Qed.

Theorem masked_activate_write_footprints d id height p pe after bs ns :
  WF d ->
  In (id, p) (process_table d) ->
  Masked.Statement.activate d height p pe = Done ((after, bs), ns) ->
  (forall a v, In (a, v) bs -> allSharedAddr a = true) ->
  LogCovered d (bodyWrites d true p) bs /\ LogCovered d (bodyWrites d false p) ns.
Proof.
  intros W Mem Act Hshared.
  pose proof (wf_process_stmt d id p W Mem) as WFproc.
  unfold Masked.Statement.activate in Act.
  apply next_done in Act as [[res [bs' ns']] [Run Act]].
  destruct res as [v|after']; [discriminate|].
  cbn [fst snd] in Act. injection Act as -> -> ->.
  pose proof (masked_process_context_entry d W p height (freshPartial pe) WFproc) as Entry.
  destruct (masked_statement_entry_writes d (process_owner p) _ height
    (process_body p) (freshPartial pe) (PFellThrough after) bs ns Entry Run) as [Wb Wn].
  split.
  - intros key bit [[a v] [InB Wt]].
    destruct (Wb a v InB) as [l [n [actual [[contexts [planned [S [C Ext]]]] Rt]]]].
    destruct (wf_store_site _ _ _ _ WFproc Blocking l (trace_context_site_origin _ _ _ _ S)) as [shape Wft].
    destruct (masked_contextual_store_coverage d W p Blocking l shape n actual a v contexts planned
      WFproc S C Ext Wft Rt key bit Wt) as [[_ Loc]|Cov].
    + exfalso. exact (allSharedAddr_no_local a v key bit (Hshared a v InB) Wt Loc).
    + exact (Cov true (fun _ => eq_refl)).
  - intros key bit [[a v] [InN Wt]].
    destruct (Wn a v InN) as [l [n [actual [[contexts [planned [S [C Ext]]]] Rt]]]].
    destruct (wf_store_site _ _ _ _ WFproc Nonblocking l (trace_context_site_origin _ _ _ _ S)) as [shape Wft].
    destruct (masked_contextual_store_coverage d W p Nonblocking l shape n actual a v contexts planned
      WFproc S C Ext Wft Rt key bit Wt) as [[Bad _]|Cov].
    + discriminate.
    + exact (Cov false (fun E => False_ind _ (Bool.diff_false_true E))).
Qed.
