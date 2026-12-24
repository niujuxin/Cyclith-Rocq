From Stdlib Require Import List Lia.
Require Import Cyclith.Check.Check.
From Cyclith.Activation.Exec Require Import HMap Value Operands Eval Address Deposit Statement.
From Cyclith.Activation.Spec Require Import Storage Operands Operators Address Statement Trace.
From Cyclith.Activation.Proofs Require Import Operands Eval Address Assignment Trace.
From Cyclith.Runtime Require Import Trace.DriverRegions Trace.LayoutBounds Trace.SelectBounds
  Trace.TargetSpan Trace.PlacementCover Trace.TraceSites Trace.SelectorConstancy
  Trace.BlockingCoverage Trace.TraceReplay.
Import ListNotations.

Definition CoveredLane d xs key bit := exists s, In s xs /\ SpanLane d s key bit.
Definition DestinationLane d ids xs key bit :=
  LocalDestination d ids (slot key) \/ CoveredLane d xs key bit.

Lemma hit_lane d l key bit n :
  TargetHit d (destinations l) (targets d l) key bit n ->
  DestinationLane d (destinations l) (writes d l) key bit.
Proof.
  intros [L|[a [M [s [off [S [H [K [C [B _]]]]]]]]]]; [now left|].
  right. exists s. split; [|split; [exact K|now exists off]].
  unfold writes. apply in_flat_map. exists a. split; [exact M|]. rewrite S,H. now left.
Qed.

Section Coverage.
Context (d : TypedDesign) (W : WF d).
Context (static_window : forall owner h env s w w',
  runWindow d (ne_head (design_roots d))
    (statementBody (runStmt d (ne_head (design_roots d))
      (List.length (function_table d) + 32)%nat)) emptyEnv s = Done w ->
  runWindow d owner (statementBody (runStmt d owner h)) env s = Done w' -> w=w').

Context (owner : InstanceId) (h : nat) (env : Env).
Let run := statementBody (runStmt d owner h).

Lemma trace_target l shape addr : WFTarget d (InstanceOwner owner) l shape ->
  resolveTarget d owner run env l = Done addr ->
  TraceBound d (destinations l) (targets d l) addr.
Proof.
  apply (target_trace_bound d W (fun t z => shape_complete d t z W) static_window
    (fun t base s out o r e w u => select_bounds dimension_bound d t base s out o r e w u W)
    (fun t q fi p off n => member_bound d t q fi p off n W) owner h env (InstanceOwner owner)).
Qed.

(* Quantify over a containing footprint so a concatenation can use its two
   induction hypotheses independently. Within needs only the prefix rule. *)
Lemma resolved_good key bit (P : Prop) l : forall shape addr,
  WFTarget d (InstanceOwner owner) l shape -> resolveTarget d owner run env l = Done addr ->
  (DestinationLane d (destinations l) (writes d l) key bit -> P) ->
  GoodAddress key bit (fun _ _ _ => P) addr.
Proof.
  induction l as [ann i|ann l IH sel|ann l IH fi|ann ls IH| |l IH ls J]
      using LValue_mut with (P0 := fun ls => forall width aa,
        WritePaths d (InstanceOwner owner) ls -> SeqWidth d (targetViews ls) width ->
        resolveTargets d owner run env ls = Done aa ->
        (DestinationLane d (destinationList ls)
          (flat_map (fun a => match baseSpan a with Some s => if shared d (storage s) then [s] else []
                               | None => [] end) (targetList d ls)) key bit -> P) ->
        GoodAddresses key bit (fun _ _ _ => P) P aa).
  5: { intros width aa _ _ [= <-] _. exact I. }
  5: { intros width aa [A B] [q [n [T [U _]]]] R H.
       cbn [resolveTargets] in R. apply next_done in R. destruct R as [a [E R]].
       apply next_done in R. destruct R as [tail [F [= <-]]].
       cbn [GoodAddresses]. cbn [destinationList targetList] in H. rewrite flat_map_app in H.
       split; [split; [eapply (IH (Packed q) a (conj A T) E)|tauto]|eapply (J n tail B U F)].
       all: intros [[i [decl [K [M Rest]]]]|[s [M S]]]; apply H;
         [left; exists i,decl; rewrite in_app_iff; tauto|right; exists s; rewrite in_app_iff; tauto]. }
  all: intros shape addr T R H; pose proof (trace_target _ _ _ T R) as B;
    assert (C : TraceCover key bit (fun _ _ _ => P) addr) by
      (intros path lo w seg D G [n L]; apply H; eapply hit_lane; eapply B; eassumption);
    cbn [resolveTarget] in R; apply next_done in R; destruct R as [layout [_ R]];
    repeat (apply next_done in R; destruct R as [? [? R]]); injection R as <-;
    (split; [exact C|try exact I]).
  destruct shape as [p|]; [|now destruct T as [_ [_ []]]].
  destruct T as [A [_ [width [U _]]]]. eapply IH; eassumption.
Qed.

Theorem resolved_root_layout l shape layout k :
  WFTarget d (InstanceOwner owner) l shape ->
  resolveTarget d owner run env l = Done (RootAt layout k) -> SlotLayout d owner k layout.
Proof.
  intros T R. pose proof (target_shape _ _ _ _ _ _ _ _ (proj1 (proj1 W)) T R) as E.
  cbn [addressLayout] in E. subst shape. destruct l; cbn [resolveTarget] in R;
    repeat (apply next_done in R; destruct R as [? [? R]]); try discriminate.
  injection R as -> ->. match goal with D : destination _ _ _ = Done _ |- _ =>
    apply destination_exact in D; eapply (proj1 (target_root_info d W
      (fun t z => shape_complete d t z W) _ _ _ _ _ _ T D)) end.
Qed.

Theorem resolved_target_covered l shape addr value key bit :
  WFTarget d (InstanceOwner owner) l shape -> resolveTarget d owner run env l = Done addr ->
  WriteTarget (addr,value) key bit -> DestinationLane d (destinations l) (writes d l) key bit.
Proof.
  intros T R H. pose proof (resolved_good key bit _ l shape addr T R (fun x => x)) as G.
  destruct addr as [layout k| |].
  1: { destruct H as [K [n N]]. apply (hit_lane _ _ _ _ n).
    eapply (trace_target _ _ _ T R (positions key) bit 1%positive
      (Build_Segment key bit 1%positive) key bit n).
    + cbn [Traces]. destruct key; cbn in *. now subst.
    + (* A root denotes every valid lane, not just the lane at offset zero. *)
      unfold Covers, bitLimit. cbn. split; [reflexivity|lia].
    + cbn [startBit addressLayout]. now rewrite Z.sub_diag,Z.add_0_l. }
  all: destruct H as [pieces [p [A [I C]]]]; exact (prepare_cover _ _ _ _ _ _ _ G A I C).
Qed.
End Coverage.

Definition StaticWindows d := forall owner h env s w w',
  runWindow d (ne_head (design_roots d))
    (statementBody (runStmt d (ne_head (design_roots d))
      (List.length (function_table d) + 32)%nat)) emptyEnv s = Done w ->
  runWindow d owner (statementBody (runStmt d owner h)) env s = Done w' -> w=w'.

Lemma wf_static_windows d : WF d -> StaticWindows d.
Proof. intros W owner h e s w w'. apply static_window_unique. exact W. Qed.

Section Events.
Context (d : TypedDesign) (W : WF d).

Lemma event_coverage owner h scope s e out ws events k a v :
  WFStmt d (InstanceOwner owner) scope s ->
  TracedDerives d owner h s e out ws events -> In (eventKind k,a,v) events ->
  WritableLayout d owner (a,v) /\
  forall key bit, WriteTarget (a,v) key bit ->
    (k = Blocking /\ exists i, slot key = LocalSlot i) \/
    exists l, In (Store k l) (sites s) /\ CoveredLane d (writes d l) key bit.
Proof.
  intros F T I. destruct (traced_derives_wf_sites _ _ _ _ _ _ _ _ _ _ F T I)
    as [kind [l [shape [n [env [S [E [L R]]]]]]]].
  cbn [fst snd] in E,R. assert (kind=k) by (destruct k,kind; first [reflexivity|discriminate]). subst kind.
  split.
  - destruct a; cbn [WritableLayout fst]; try exact Logic.I.
    eapply resolved_root_layout; eassumption.
  - intros key bit A. destruct (resolved_target_covered d W (wf_static_windows d W) owner n env _ _ _ _ _ _ L R A)
      as [[i [decl [K [M [D Life]]]]]|C]; [|right; now exists l].
    left. split; [|now exists i]. destruct k; [reflexivity|].
    pose proof (wf_procedural_site _ _ _ _ F _ _ S) as P. rewrite Forall_forall in P.
    destruct (P i M) as [other [Row [_ [_ N]]]].
    apply (lookup_spec symbol_id_eq_dec _ _ _ (proj1 (proj2 (proj2 (proj1 W))))) in Row.
    specialize (N eq_refl). congruence.
Qed.

Theorem traced_nba_covered h p e out ws events :
  WFStmt d (InstanceOwner (process_owner p)) (process_scope p) (process_body p) ->
  TracedActivation d h p e out ws events ->
  Forall (WritableLayout d (process_owner p)) ws /\ LogCovered d (bodyWrites d false p) ws.
Proof.
  intros F T. assert (E : forall a v, In (a,v) ws -> In (eventKind Nonblocking,a,v) events)
    by (intros; eapply traced_activation_deferred_events; eauto).
  split.
  - apply Forall_forall. intros [a v] I. exact (proj1 (event_coverage _ _ _ _ _ _ _ _ Nonblocking a v F T (E a v I))).
  - intros key bit [[a v] [I A]].
    destruct (proj2 (event_coverage _ _ _ _ _ _ _ _ Nonblocking a v F T (E a v I)) key bit A)
      as [[Bad _]|[l [S [span [M C]]]]]; [discriminate|].
    exists span. split; [eapply body_writes_site; [exact S|discriminate|exact M]|exact C].
Qed.

Theorem traced_blocking_lanes h p e out ws events :
  WFStmt d (InstanceOwner (process_owner p)) (process_scope p) (process_body p) ->
  TracedActivation d h p e out ws events ->
  forall a v, In (EventBlocking,a,v) events ->
    WritableLayout d (process_owner p) (a,v) /\
    forall key bit, WriteTarget (a,v) key bit ->
      (exists i, slot key = LocalSlot i) \/ CoveredLane d (bodyWrites d true p) key bit.
Proof.
  intros F T a v I. destruct (event_coverage _ _ _ _ _ _ _ _ Blocking a v F T I) as [L C].
  split; [exact L|]. intros key bit A. destruct (C key bit A) as [[_ Loc]|[l [S [span [M B]]]]].
  - now left.
  - right. exists span. split; [eapply body_writes_site; [exact S|auto|exact M]|exact B].
Qed.

Theorem traced_blocking_covered h p e out ws events :
  WFStmt d (InstanceOwner (process_owner p)) (process_scope p) (process_body p) ->
  TracedActivation d h p e out ws events ->
  Forall (WritableLayout d (process_owner p)) (blockingWrites events) /\
  LogCovered d (bodyWrites d true p) (blockingWrites events).
Proof.
  intros F T. pose proof (traced_blocking_lanes _ _ _ _ _ _ F T) as B. split.
  - apply Forall_forall. intros [[l k| |] v] I; try exact Logic.I.
    exact (proj1 (B _ _ (proj1 (blockingWrites_root_origin _ _ _ _ I)))).
  - apply blockingWrites_covered. intros a v I. exact (proj2 (B a v I)).
Qed.
End Events.

Lemma wf_process_stmt d id p : WF d -> In (id,p) (process_table d) ->
  WFStmt d (InstanceOwner (process_owner p)) (process_scope p) (process_body p).
Proof.
  intros [_ [_ [_ [_ [_ [_ [_ [_ [_ [P _]]]]]]]]]] I.
  rewrite Forall_forall in P. exact (proj2 (proj2 (proj2 (proj2 (proj2 (P (id,p) I)))))).
Qed.

(* This statement is independent of edge classification and scheduler order. *)
Theorem activation_write_footprints d id h p e after ws events :
  WF d -> In (id,p) (process_table d) ->
  TracedActivation d h p e (FellThrough after) ws events ->
  LogCovered d (bodyWrites d true p) (blockingWrites events) /\
  LogCovered d (bodyWrites d false p) ws /\
  commitWrites (freshFrame e) (blockingWrites events) = Done (freshFrame after) /\
  nbaProjection events = ws.
Proof.
  intros W M T. pose proof (wf_process_stmt _ _ _ W M) as F.
  destruct (traced_activation_replay _ _ _ _ _ _ _ T) as [N R].
  exact (conj (proj2 (traced_blocking_covered d W _ _ _ _ _ _ F T))
    (conj (proj2 (traced_nba_covered d W _ _ _ _ _ _ F T))
      (conj (blockingWrites_replay _ _ _ R) N))).
Qed.

Corollary activate_write_footprints d id h p e after ws :
  WF d -> In (id,p) (process_table d) -> activate d h p e = Done (FellThrough after,ws) ->
  exists events, TracedActivation d h p e (FellThrough after) ws events /\
    LogCovered d (bodyWrites d true p) (blockingWrites events) /\
    LogCovered d (bodyWrites d false p) ws /\
    commitWrites (freshFrame e) (blockingWrites events) = Done (freshFrame after) /\
    nbaProjection events = ws.
Proof.
  intros W M A. apply traced_activation_exact in A. destruct A as [events T].
  exists events. split; [exact T|eapply activation_write_footprints; eassumption].
Qed.
