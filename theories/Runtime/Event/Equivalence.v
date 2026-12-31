From Stdlib Require Import List Bool Lia FMapPositive.
Require Export Cyclith.Runtime.Event.EventState.
Require Export Cyclith.Runtime.Event.DriverFootprints.
Require Export Cyclith.Runtime.Event.Scheduler.
Require Export Cyclith.Runtime.Event.Confluence.
Require Export Cyclith.Runtime.Event.Simulation.
Require Export Cyclith.Runtime.Cycle.DesignCertificate.
Require Export Cyclith.Runtime.Composition.Composition.
Require Import Cyclith.Check.Check.
Require Import Cyclith.Activation.Proofs.Operands.
Require Import Cyclith.Runtime.Composition.FlatHeight.
Require Import Cyclith.Runtime.Core.PatchFits.
Require Import Cyclith.Runtime.Edge.Preservation.
Require Import Cyclith.Runtime.Cycle.MaskedMTrs.
Require Import Cyclith.Runtime.Native.NativeMTrs.
Import ListNotations.

(* ========================================================================= *)
(* 1. Multi-Cycle Event Trace and Flat Runtime Unpacking                     *)
(* ========================================================================= *)

Inductive EventTrace (d : TypedDesign) (clocks : list SymbolId) (h : nat)
    (ports : list PortDescriptor)
    : EventState -> list (InputsState * OutputsState) -> EventState -> Prop :=
| ET_nil : forall s,
    EventTrace d clocks h ports s [] s
| ET_cons : forall s_prev i o s_mid rest s_next s_end,
    TrsI d clocks h i s_prev s_mid ->
    extractOutputs ports s_mid = Done o ->
    TrsC d clocks h s_mid s_next ->
    EventTrace d clocks h ports s_next rest s_end ->
    EventTrace d clocks h ports s_prev ((i, o) :: rest) s_end.

Lemma eventTrace_app d clocks h ports s0 t1 s1 t2 s2 :
  EventTrace d clocks h ports s0 t1 s1 ->
  EventTrace d clocks h ports s1 t2 s2 ->
  EventTrace d clocks h ports s0 (t1 ++ t2) s2.
Proof.
  intro H1. induction H1 as [s | s_prev i o s_mid rest s_next s_end Hi Ho Hc Hrest IH];
    intro H2; cbn [app]; [exact H2|].
  exact (ET_cons d clocks h ports s_prev i o s_mid (rest ++ t2) s_next s2 Hi Ho Hc (IH H2)).
Qed.

Lemma maskedSettle_unique_flags d clocks imports n h i r0 settled :
  maskedSettle d clocks imports n h i r0 = Done settled ->
  uniqueInputTargets d = true /\ uniqueActivePortInternals d = true.
Proof.
  unfold maskedSettle, runCapacityDesign.
  destruct (uniqueInputTargets d && uniqueActivePortInternals d) eqn:Hu; [|discriminate].
  intros _. exact (proj1 (andb_true_iff _ _) Hu).
Qed.

Lemma uniqueInputTargets_of_postNbaSettled d clocks h i r1 :
  PostNbaSettled d clocks h i r1 ->
  uniqueInputTargets d = true /\ uniqueActivePortInternals d = true.
Proof.
  intros [n1 [settled1 Hms]].
  exact (maskedSettle_unique_flags d clocks emptyImports n1 h i r1 settled1 Hms).
Qed.

Lemma rtStates_empty rt :
  concrete_imports rt = emptyImports ->
  rtStates rt = emptyEtrs.
Proof.
  intro Hflat. unfold rtStates. rewrite Hflat. reflexivity.
Qed.

Lemma flat_concreteMaskedCycleRun_unpack rt n h i r0 u o ports :
  let d := concrete_design rt in
  let clocks := concrete_clocks rt in
  concrete_imports rt = emptyImports ->
  concreteOutputs rt = Done ports ->
  concreteMaskedCycleRun rt n h i r0 = Done (u, o) ->
  exists settled,
    maskedSettle d clocks emptyImports n h i r0 = Done settled /\
    uniqueInputTargets d = true /\
    uniqueActivePortInternals d = true /\
    InputsFit d clocks i /\
    edgeTree d emptyExternalUpdate (List.length (instance_table d)) h (rootInstance d) settled = Done u /\
    extractPartialOutputs ports settled = Done o /\
    PatchFits.UpdateFits d emptyEtrs (rootInstance d) u.
Proof.
  intros d clocks Hflat Hports Hrun.
  apply concreteMaskedCycleRun_exact in Hrun
    as [inputs [ports0 [_ [Hports0 [settled [Hms [_ [_ [Hedge Hout]]]]]]]]].
  assert (ports0 = ports) by congruence. subst ports0.
  rewrite Hflat in Hms, Hedge.
  destruct (maskedSettle_unique_flags d clocks emptyImports n h i r0 settled Hms)
    as [Huniq Hact].
  destruct (Simulation.maskedSettle_unpack d clocks n h i r0 settled Hms)
    as [_ [_ [_ [_ [_ [_ Ifit]]]]]].
  change (externalUpdate d clocks emptyImports h settled) with emptyExternalUpdate in Hedge.
  pose proof (edgePhase_edgeTree d emptyExternalUpdate h ports settled u o Hedge) as Htree.
  assert (Hufit : PatchFits.UpdateFits d emptyEtrs (rootInstance d) u).
  { eapply (edgeTree_updateFits d emptyExternalUpdate emptyEtrs);
      [intros; reflexivity | intros ? ? ? D; discriminate | exact Htree]. }
  exists settled.
  exact (conj Hms (conj Huniq (conj Hact (conj Ifit (conj Htree (conj Hout Hufit)))))).
Qed.

Lemma flat_concreteMaskedCycleRun_flops_fit rt n h i r0 u o :
  let d := concrete_design rt in
  concrete_imports rt = emptyImports ->
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  concreteMaskedCycleRun rt n h i r0 = Done (u, o) ->
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) (trsT r0 u).
Proof.
  intros d Hflat Hfit Hrun.
  pose proof (proj1 (concreteMaskedCycleRun_exact rt n h i r0 (u, o)) Hrun)
    as [_ [ports [_ [Hports _]]]].
  destruct (flat_concreteMaskedCycleRun_unpack rt n h i r0 u o ports Hflat Hports Hrun)
    as [_ [_ [_ [_ [_ [_ [_ Hufit]]]]]]].
  exact (PatchFits.trsT_flops_fit d emptyEtrs (rootInstance d) r0 u Hfit Hufit).
Qed.

Lemma concreteMaskedCycleRun_height rt n h k i s result :
  h <= k ->
  concreteMaskedCycleRun rt n h i s = Done result ->
  concreteMaskedCycleRun rt n k i s = Done result.
Proof.
  intros Hle Hrun.
  unfold concreteMaskedCycleRun, runMasked in Hrun |- *.
  destruct (concreteInputs rt) as [ins| | | |]; cbn [next] in Hrun |- *; try discriminate.
  destruct (concreteOutputs rt) as [ports| | | |]; cbn [next] in Hrun |- *; try discriminate.
  apply next_done in Hrun as [settled [Hms Hedge]].
  rewrite (maskedSettle_height _ _ _ n h k i s settled Hle Hms). cbn [next].
  exact (EdgePhase_height _ _ _ h k ports settled result Hle
    (externalUpdate_height (concrete_design rt) (concrete_clocks rt) (concrete_imports rt) h k settled Hle)
    Hedge).
Qed.

Lemma trsInit_preserves_invariants d clocks h r0 s_init :
  StaticValid d ->
  uniqueInputTargets d = true ->
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  TrsInit d clocks h r0 s_init ->
  EventStateFit d s_init /\
  AllDeclaredPresent d s_init /\
  AllCombConsistent d clocks h s_init /\
  FlopsMatch d s_init r0 /\
  InputsMatch d clocks s_init (zeroInputs d clocks).
Proof.
  intros Valid Huniq FlopsFit0 [s0 [c1 [Hinit [[Hsteps Hq] <-]]]].
  destruct (initEventState_sound d r0 s0 FlopsFit0 Hinit) as [Fit0 [Decl0 Fm0]].
  pose proof (Confluence.initEventState_inputsMatch_zeroInputs d (proj1 Valid) clocks r0 s0 FlopsFit0 Hinit) as Im0.
  pose proof (schedulerInv_init d clocks h s0 Fit0 Decl0) as Inv0.
  pose proof (schedulerInv_steps d clocks h _ c1 Valid Huniq Inv0 Hsteps) as Inv1.
  pose proof (schedulerInv_quiescent_consistent d clocks h c1 Inv1 Hq) as Cons1.
  assert (Hcomb0 : forall ev,
    In ev (cfg_active (mkEventConfig s0 (map EvComb (enumerateDrivers d clocks (fun _ => false))) [] [])) ->
    exists drv, ev = EvComb drv).
  { cbn [cfg_active]. intros ev Hin. apply in_map_iff in Hin as [drv [<- _]]. eauto. }
  pose proof (execSteps_comb_only_preserves_flopsMatch d clocks h r0 _ c1 Valid Huniq Inv0 Hcomb0 eq_refl Fm0 Hsteps) as Fm1.
  pose proof (execSteps_preserves_inputsMatch d clocks h (zeroInputs d clocks) _ c1 Valid Huniq
    (zeroInputs_fit d clocks) Inv0 Im0 Hsteps) as Im1.
  exact (conj (proj1 Inv1) (conj (proj1 (proj2 Inv1)) (conj Cons1 (conj Fm1 Im1)))).
Qed.

(* ========================================================================= *)
(* 2. Single-Cycle Event-Driven Equivalence                                  *)
(* ========================================================================= *)

Theorem cycle_event_equivalence rt n h i r0 u o ports s_prev :
  let d := concrete_design rt in
  let clocks := concrete_clocks rt in
  concrete_imports rt = emptyImports ->
  concreteOutputs rt = Done ports ->
  concreteMaskedCycleRun rt n h i r0 = Done (u, o) ->
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  EventStateFit d s_prev ->
  AllDeclaredPresent d s_prev ->
  FlopsMatch d s_prev r0 ->
  AllCombConsistent d clocks h s_prev ->
  exists settled,
    maskedSettle d clocks emptyImports n h i r0 = Done settled /\
    (* Unconditional TrsI existence *)
    (exists s_mid,
       TrsI d clocks h i s_prev s_mid /\
       EventStateFit d s_mid /\
       AllDeclaredPresent d s_mid /\
       StateMatches d settled s_mid /\
       extractOutputs ports s_mid = Done o /\
       AllCombConsistent d clocks h s_mid /\
       FlopsMatch d s_mid r0 /\
       InputsMatch d clocks s_mid i) /\
    (* Unconditional TrsI observational confluence *)
    (forall s_mid,
       TrsI d clocks h i s_prev s_mid ->
       EventStateFit d s_mid /\
       AllDeclaredPresent d s_mid /\
       StateMatches d settled s_mid /\
       extractOutputs ports s_mid = Done o /\
       AllCombConsistent d clocks h s_mid /\
       FlopsMatch d s_mid r0 /\
       InputsMatch d clocks s_mid i) /\
    (* Unconditional TrsC observational confluence *)
    (forall s_mid s_next,
       TrsI d clocks h i s_prev s_mid ->
       TrsC d clocks h s_mid s_next ->
       EventStateFit d s_next /\
       AllDeclaredPresent d s_next /\
       AllCombConsistent d clocks h s_next /\
       FlopsMatch d s_next (trsT r0 u) /\
       InputsMatch d clocks s_next i /\
       (forall n1 settled1,
          maskedSettle d clocks emptyImports n1 h i (trsT r0 u) = Done settled1 ->
          StateMatches d settled1 s_next)) /\
    (* Conditional TrsI ; TrsC existence *)
    (ActiveDrainsAfterBlockers d clocks h ->
     PostNbaSettled d clocks h i (trsT r0 u) ->
     exists s_mid s_next,
       TrsI d clocks h i s_prev s_mid /\
       extractOutputs ports s_mid = Done o /\
       TrsC d clocks h s_mid s_next /\
       EventStateFit d s_next /\
       AllDeclaredPresent d s_next /\
       AllCombConsistent d clocks h s_next /\
       FlopsMatch d s_next (trsT r0 u) /\
       InputsMatch d clocks s_next i /\
       (forall n1 settled1,
          maskedSettle d clocks emptyImports n1 h i (trsT r0 u) = Done settled1 ->
          StateMatches d settled1 s_next)).
Proof.
  intros d clocks Hflat Hports Hrun FlopsFit0 FitPrev DeclPrev FmPrev ConsPrev.
  pose proof (concrete_static_valid rt) as Valid.
  destruct (flat_concreteMaskedCycleRun_unpack rt n h i r0 u o ports Hflat Hports Hrun)
    as [settled [Hms [Huniq [_ [Ifit [Htree [Hout _]]]]]]].
  exists settled. split; [exact Hms|].
  pose proof (trsI_exists d clocks h n ports s_prev i r0 settled o
    Valid Huniq FitPrev DeclPrev FmPrev FlopsFit0 ConsPrev Hms Hout) as HtrsI_ex.
  split; [exact HtrsI_ex|].
  assert (HtrsI_conf : forall s_mid,
    TrsI d clocks h i s_prev s_mid ->
    EventStateFit d s_mid /\
    AllDeclaredPresent d s_mid /\
    StateMatches d settled s_mid /\
    extractOutputs ports s_mid = Done o /\
    AllCombConsistent d clocks h s_mid /\
    FlopsMatch d s_mid r0 /\
    InputsMatch d clocks s_mid i).
  { intros s_mid Hi.
    destruct (trsI_matches_settled d clocks n h ports i r0 settled o s_prev s_mid
      Valid Huniq FitPrev DeclPrev FmPrev FlopsFit0 ConsPrev Hms Hout Hi)
      as (FitM & DeclM & ConsM & FmM & ImM & MatchM & OutM).
    exact (conj FitM (conj DeclM (conj MatchM (conj OutM (conj ConsM (conj FmM ImM)))))). }
  split; [exact HtrsI_conf|].
  split.
  - intros s_mid s_next Hi Hc.
    destruct (HtrsI_conf s_mid Hi) as (FitM & DeclM & MatchM & _ & ConsM & FmM & ImM).
    destruct (trsC_matches_edgePhase d clocks h settled i r0 u s_mid s_next
      Valid Huniq FlopsFit0 Ifit MatchM DeclM FmM ImM ConsM Htree Hc)
      as (FitN & DeclN & ConsN & FmN & ImN).
    refine (conj FitN (conj DeclN (conj ConsN (conj FmN (conj ImN _))))).
    intros n1 settled1 Hms1.
    exact (settled_stateMatches_of_consistent d clocks n1 h i (trsT r0 u) settled1 s_next
      Valid FitN DeclN FmN ImN ConsN Hms1).
  - intros Hdrain Hpost.
    destruct HtrsI_ex as [s_mid (Hi & FitM & DeclM & MatchM & OutM & ConsM & FmM & ImM)].
    destruct (trsC_exists d clocks h s_mid i r0 settled u
      Valid Huniq Hdrain FitM DeclM FmM ImM FlopsFit0 ConsM MatchM Htree Hpost)
      as [s_next (Hc & FitN & DeclN & FmN & ImN & ConsN & HmatchN)].
    exists s_mid, s_next.
    exact (conj Hi (conj OutM (conj Hc (conj FitN (conj DeclN (conj ConsN (conj FmN (conj ImN HmatchN)))))))).
Qed.

Corollary cycle_event_equivalence_latch_free rt n h i r0 u o ports s_prev
    s_mid1 s_mid2 s_next1 s_next2 :
  let d := concrete_design rt in
  let clocks := concrete_clocks rt in
  concrete_imports rt = emptyImports ->
  concreteOutputs rt = Done ports ->
  concreteMaskedCycleRun rt n h i r0 = Done (u, o) ->
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  EventStateFit d s_prev ->
  AllDeclaredPresent d s_prev ->
  FlopsMatch d s_prev r0 ->
  AllCombConsistent d clocks h s_prev ->
  TrsI d clocks h i s_prev s_mid1 ->
  TrsI d clocks h i s_prev s_mid2 ->
  TrsC d clocks h s_mid1 s_next1 ->
  TrsC d clocks h s_mid2 s_next2 ->
  (forall settled,
     maskedSettle d clocks emptyImports n h i r0 = Done settled ->
     AllDrivenKnown d clocks settled s_mid1) ->
  EventStateEq s_mid1 s_mid2 /\
  (forall n1 settled1,
     maskedSettle d clocks emptyImports n1 h i (trsT r0 u) = Done settled1 ->
     AllDrivenKnown d clocks settled1 s_next1 ->
     EventStateEq s_next1 s_next2).
Proof.
  intros d clocks Hflat Hports Hrun FlopsFit0 FitPrev DeclPrev FmPrev ConsPrev
    Hi1 Hi2 Hc1 Hc2 Hknown.
  pose proof (concrete_static_valid rt) as Valid.
  pose proof (proj1 Valid) as W.
  destruct (flat_concreteMaskedCycleRun_unpack rt n h i r0 u o ports Hflat Hports Hrun)
    as [settled [Hms [Huniq [_ [Ifit [Htree [Hout _]]]]]]].
  pose proof (trsI_latch_free_strict_confluence d clocks n h ports i r0 settled o s_prev s_mid1 s_mid2
    Valid Huniq FitPrev DeclPrev FmPrev FlopsFit0 ConsPrev Hms Hout Hi1 Hi2
    (Hknown settled Hms)) as Hmid_eq.
  split; [exact Hmid_eq|].
  intros n1 settled1 Hms1 Kn1.
  destruct (trsI_matches_settled d clocks n h ports i r0 settled o s_prev s_mid1
    Valid Huniq FitPrev DeclPrev FmPrev FlopsFit0 ConsPrev Hms Hout Hi1)
    as (FitM1 & DeclM1 & ConsM1 & FmM1 & ImM1 & MatchM1 & _).
  destruct (trsI_matches_settled d clocks n h ports i r0 settled o s_prev s_mid2
    Valid Huniq FitPrev DeclPrev FmPrev FlopsFit0 ConsPrev Hms Hout Hi2)
    as (FitM2 & DeclM2 & ConsM2 & FmM2 & ImM2 & MatchM2 & _).
  destruct (trsC_matches_settled d clocks n1 h settled i r0 u settled1 s_mid1 s_next1
    Valid Huniq FlopsFit0 Ifit MatchM1 DeclM1 FmM1 ImM1 ConsM1 Htree Hms1 Hc1)
    as (_ & _ & _ & _ & _ & MatchN1).
  destruct (trsC_matches_settled d clocks n1 h settled i r0 u settled1 s_mid2 s_next2
    Valid Huniq FlopsFit0 Ifit MatchM2 DeclM2 FmM2 ImM2 ConsM2 Htree Hms1 Hc2)
    as (_ & _ & _ & _ & _ & MatchN2).
  destruct (trsC_preserves_keys_and_nondriven d clocks h s_mid1 s_next1
    Valid Huniq FitM1 DeclM1 ConsM1 Hc1) as [Hkey1 Hnd1].
  destruct (trsC_preserves_keys_and_nondriven d clocks h s_mid2 s_next2
    Valid Huniq FitM2 DeclM2 ConsM2 Hc2) as [Hkey2 Hnd2].
  apply (latch_free_strict_confluence_driven d clocks settled1 s_next1 s_next2
    W MatchN1 MatchN2); [| |exact Kn1].
  - intros path n1' n2' k D1 D2.
    destruct Hmid_eq as [Sk12 Eq12].
    pose proof (eventStateFit_sameSkeleton d s_mid1 s_next1 FitM1 (proj1 MatchN1)) as SkM1N1.
    destruct (proj2 (SkM1N1 path) (ex_intro _ n1' D1)) as [m1 Dm1].
    destruct (proj1 (Sk12 path) (ex_intro _ m1 Dm1)) as [m2 Dm2].
    pose proof (Hkey1 path m1 n1' k Dm1 D1) as E1.
    pose proof (Eq12 path m1 m2 k Dm1 Dm2) as E12.
    pose proof (Hkey2 path m2 n2' k Dm2 D2) as E2.
    rewrite <- E1, E12, E2. reflexivity.
  - intros path sym bit Hnd.
    rewrite (Hnd1 path sym bit Hnd), (Hnd2 path sym bit Hnd).
    exact (eventStateEq_same_obs s_mid1 s_mid2 path sym bit Hmid_eq).
Qed.

(* ========================================================================= *)
(* 3. Multi-Cycle Flat Trace Equivalence                                     *)
(* ========================================================================= *)

Inductive BoundedCycles (rt : ConcreteCycleRuntime) (h : nat)
    : FlopsState -> list (InputsState * OutputsState) -> FlopsState -> Prop :=
| bcycles_nil : forall s,
    BoundedCycles rt h s [] s
| bcycles_cons : forall s i o u rest last,
    BoundedDesignCycle rt h i s u o ->
    BoundedCycles rt h (trsT s u) rest last ->
    BoundedCycles rt h s ((i, o) :: rest) last.

Inductive CycleStepIn (rt : ConcreteCycleRuntime)
    : FlopsState -> list (InputsState * OutputsState) ->
      FlopsState -> InputsState -> FlopsUpdate -> OutputsState -> Prop :=
| CSI_head : forall s i o u rest,
    MaskedDesignCycle rt i s u o ->
    CycleStepIn rt s ((i, o) :: rest) s i u o
| CSI_tail : forall s i0 o0 u0 rest s' i' u' o',
    MaskedDesignCycle rt i0 s u0 o0 ->
    CycleStepIn rt (trsT s u0) rest s' i' u' o' ->
    CycleStepIn rt s ((i0, o0) :: rest) s' i' u' o'.

Lemma cycles_to_boundedCycles rt r0 trace r_end :
  Cycles rt r0 trace r_end ->
  exists h0, forall h, h0 <= h -> BoundedCycles rt h r0 trace r_end.
Proof.
  intro Hc. induction Hc as [s | s i o u rest last [n [h1 Hrun]] Hrest [h2 IH]].
  - exists 0. intros h _. apply bcycles_nil.
  - exists (Nat.max h1 h2). intros h Hle.
    apply (bcycles_cons rt h s i o u rest last).
    + exists n. exact (concreteMaskedCycleRun_height rt n h1 h i s (u, o) ltac:(lia) Hrun).
    + exact (IH h ltac:(lia)).
Qed.

Lemma boundedCycles_to_cycles rt h r0 trace r_end :
  BoundedCycles rt h r0 trace r_end ->
  Cycles rt r0 trace r_end.
Proof.
  intro Hbc. induction Hbc as [s | s i o u rest last [n Hrun] Hrest IH].
  - apply cycles_nil.
  - eapply cycles_cons; [exists n, h; exact Hrun | exact IH].
Qed.

Lemma boundedCycles_height rt h h' r0 trace r_end :
  h <= h' ->
  BoundedCycles rt h r0 trace r_end ->
  BoundedCycles rt h' r0 trace r_end.
Proof.
  intros Hle Hbc. induction Hbc as [s | s i o u rest last [n Hrun] Hrest IH].
  - apply bcycles_nil.
  - apply (bcycles_cons rt h' s i o u rest last).
    + exists n. exact (concreteMaskedCycleRun_height rt n h h' i s (u, o) Hle Hrun).
    + exact IH.
Qed.

Lemma postNbaSettled_height d clocks h h' i r1 :
  h <= h' ->
  PostNbaSettled d clocks h i r1 ->
  PostNbaSettled d clocks h' i r1.
Proof.
  intros Hle [n1 [settled1 Hms]].
  exists n1, settled1.
  exact (maskedSettle_height d clocks emptyImports n1 h h' i r1 settled1 Hle Hms).
Qed.

Lemma boundedCycles_eventTrace_confluence_from rt h ports r0 trace r_end s0 :
  let d := concrete_design rt in
  let clocks := concrete_clocks rt in
  concrete_imports rt = emptyImports ->
  concreteOutputs rt = Done ports ->
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  EventStateFit d s0 ->
  AllDeclaredPresent d s0 ->
  FlopsMatch d s0 r0 ->
  AllCombConsistent d clocks h s0 ->
  BoundedCycles rt h r0 trace r_end ->
  forall trace' s_end,
    EventTrace d clocks h ports s0 trace' s_end ->
    map fst trace' = map fst trace ->
    trace' = trace /\
    EventStateFit d s_end /\
    AllDeclaredPresent d s_end /\
    AllCombConsistent d clocks h s_end /\
    FlopsMatch d s_end r_end.
Proof.
  intros d clocks Hflat Hports Hfit0 Fit0 Decl0 Fm0 Cons0 Hbc.
  revert s0 Hfit0 Fit0 Decl0 Fm0 Cons0.
  induction Hbc as [r | r i o u rest last [n Hrun] Hrest IH];
    intros s0 Hfit0 Fit0 Decl0 Fm0 Cons0 trace' s_end Het Hmap.
  - destruct trace' as [|[i' o'] rest']; [|discriminate].
    inversion Het; subst.
    exact (conj eq_refl (conj Fit0 (conj Decl0 (conj Cons0 Fm0)))).
  - destruct trace' as [|[i' o'] rest']; [discriminate|].
    cbn [map fst] in Hmap. injection Hmap as -> HmapRest.
    inversion Het as [|s_prev0 i0 o0 s_mid0 rest0 s_next0 s_end0 Hi Hout Hc HetRest]; subst.
    destruct (cycle_event_equivalence rt n h i r u o ports s0
      Hflat Hports Hrun Hfit0 Fit0 Decl0 Fm0 Cons0)
      as [settled [_ [_ [HtrsI_conf [HtrsC_conf _]]]]].
    destruct (HtrsI_conf s_mid0 Hi) as (_ & _ & _ & HoutEq & _).
    assert (o' = o) by congruence. subst o'.
    destruct (HtrsC_conf s_mid0 s_next0 Hi Hc) as (FitN & DeclN & ConsN & FmN & _).
    pose proof (flat_concreteMaskedCycleRun_flops_fit rt n h i r u o Hflat Hfit0 Hrun) as HfitN.
    destruct (IH s_next0 HfitN FitN DeclN FmN ConsN rest' s_end HetRest HmapRest)
      as (HrestEq & FitE & DeclE & ConsE & FmE).
    subst rest'.
    exact (conj eq_refl (conj FitE (conj DeclE (conj ConsE FmE)))).
Qed.

Lemma boundedCycles_eventTrace_exists_from rt h ports r0 trace r_end s0 :
  let d := concrete_design rt in
  let clocks := concrete_clocks rt in
  concrete_imports rt = emptyImports ->
  concreteOutputs rt = Done ports ->
  ActiveDrainsAfterBlockers d clocks h ->
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  EventStateFit d s0 ->
  AllDeclaredPresent d s0 ->
  FlopsMatch d s0 r0 ->
  AllCombConsistent d clocks h s0 ->
  BoundedCycles rt h r0 trace r_end ->
  (forall s i u o,
     CycleStepIn rt r0 trace s i u o ->
     PostNbaSettled d clocks h i (trsT s u)) ->
  exists s_end,
    EventTrace d clocks h ports s0 trace s_end /\
    EventStateFit d s_end /\
    AllDeclaredPresent d s_end /\
    AllCombConsistent d clocks h s_end /\
    FlopsMatch d s_end r_end.
Proof.
  intros d clocks Hflat Hports Hdrain Hfit0 Fit0 Decl0 Fm0 Cons0 Hbc.
  revert s0 Hfit0 Fit0 Decl0 Fm0 Cons0.
  induction Hbc as [r | r i o u rest last [n Hrun] Hrest IH];
    intros s0 Hfit0 Fit0 Decl0 Fm0 Cons0 Hpost.
  - exists s0.
    exact (conj (ET_nil d clocks h ports s0) (conj Fit0 (conj Decl0 (conj Cons0 Fm0)))).
  - assert (Hmdc : MaskedDesignCycle rt i r u o) by (exists n, h; exact Hrun).
    pose proof (Hpost r i u o (CSI_head rt r i o u rest Hmdc)) as Hpost0.
    destruct (cycle_event_equivalence rt n h i r u o ports s0
      Hflat Hports Hrun Hfit0 Fit0 Decl0 Fm0 Cons0)
      as [settled [_ [_ [_ [_ Hstep_ex]]]]].
    destruct (Hstep_ex Hdrain Hpost0)
      as [s_mid [s_next (Hi & Hout & Hc & FitN & DeclN & ConsN & FmN & _)]].
    pose proof (flat_concreteMaskedCycleRun_flops_fit rt n h i r u o Hflat Hfit0 Hrun) as HfitN.
    assert (HpostRest : forall s' i' u' o',
      CycleStepIn rt (trsT r u) rest s' i' u' o' ->
      PostNbaSettled d clocks h i' (trsT s' u')).
    { intros s' i' u' o' Hcsi.
      exact (Hpost s' i' u' o' (CSI_tail rt r i o u rest s' i' u' o' Hmdc Hcsi)). }
    destruct (IH s_next HfitN FitN DeclN FmN ConsN HpostRest)
      as [s_end (HetRest & FitE & DeclE & ConsE & FmE)].
    exists s_end.
    exact (conj (ET_cons d clocks h ports s0 i o s_mid rest s_next s_end Hi Hout Hc HetRest)
                (conj FitE (conj DeclE (conj ConsE FmE)))).
Qed.

Theorem boundedCycles_event_trace_equiv rt h ports r0 trace r_end :
  let d := concrete_design rt in
  let clocks := concrete_clocks rt in
  concrete_imports rt = emptyImports ->
  concreteOutputs rt = Done ports ->
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  BoundedCycles rt h r0 trace r_end ->
  (* Unconditional multi-cycle observational confluence *)
  (uniqueInputTargets d = true ->
   forall s_init trace' s_end,
     TrsInit d clocks h r0 s_init ->
     EventTrace d clocks h ports s_init trace' s_end ->
     map fst trace' = map fst trace ->
     trace' = trace /\
     EventStateFit d s_end /\
     AllDeclaredPresent d s_end /\
     AllCombConsistent d clocks h s_end /\
     FlopsMatch d s_end r_end) /\
  (* Conditional multi-cycle existence *)
  (ActiveDrainsAfterBlockers d clocks h ->
   PostNbaSettled d clocks h (zeroInputs d clocks) r0 ->
   (forall s i u o,
      CycleStepIn rt r0 trace s i u o ->
      PostNbaSettled d clocks h i (trsT s u)) ->
   exists s_init s_end,
     TrsInit d clocks h r0 s_init /\
     EventTrace d clocks h ports s_init trace s_end /\
     EventStateFit d s_end /\
     AllDeclaredPresent d s_end /\
     AllCombConsistent d clocks h s_end /\
     FlopsMatch d s_end r_end).
Proof.
  intros d clocks Hflat Hports Hfit0 Hbc.
  pose proof (concrete_static_valid rt) as Valid.
  split.
  - intros Huniq s_init trace' s_end Hinit Het Hmap.
    destruct (trsInit_preserves_invariants d clocks h r0 s_init Valid Huniq Hfit0 Hinit)
      as (Fit0 & Decl0 & Cons0 & Fm0 & _).
    exact (boundedCycles_eventTrace_confluence_from rt h ports r0 trace r_end s_init
      Hflat Hports Hfit0 Fit0 Decl0 Fm0 Cons0 Hbc trace' s_end Het Hmap).
  - intros Hdrain [n0 [settled0 Hms0]] Hpost.
    destruct (maskedSettle_unique_flags d clocks emptyImports n0 h (zeroInputs d clocks) r0 settled0 Hms0)
      as [Huniq _].
    destruct (trsInit_exists d clocks h n0 r0 settled0 Valid Huniq Hfit0 Hms0)
      as [s_init (Hinit & Fit0 & Decl0 & _ & Cons0 & Fm0 & _)].
    destruct (boundedCycles_eventTrace_exists_from rt h ports r0 trace r_end s_init
      Hflat Hports Hdrain Hfit0 Fit0 Decl0 Fm0 Cons0 Hbc Hpost)
      as [s_end (Het & FitE & DeclE & ConsE & FmE)].
    exists s_init, s_end.
    exact (conj Hinit (conj Het (conj FitE (conj DeclE (conj ConsE FmE))))).
Qed.

Theorem boundedCycles_event_trace_equiv_at rt h ports i0 r0 trace r_end :
  let d := concrete_design rt in
  let clocks := concrete_clocks rt in
  concrete_imports rt = emptyImports ->
  concreteOutputs rt = Done ports ->
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  BoundedCycles rt h r0 trace r_end ->
  (* Unconditional multi-cycle observational confluence *)
  (uniqueInputTargets d = true ->
   forall s_init trace' s_end,
     TrsInitAt d clocks h i0 r0 s_init ->
     EventTrace d clocks h ports s_init trace' s_end ->
     map fst trace' = map fst trace ->
     trace' = trace /\
     EventStateFit d s_end /\
     AllDeclaredPresent d s_end /\
     AllCombConsistent d clocks h s_end /\
     FlopsMatch d s_end r_end) /\
  (* Conditional multi-cycle existence *)
  (ActiveDrainsAfterBlockers d clocks h ->
   PostNbaSettled d clocks h i0 r0 ->
   (forall s i u o,
      CycleStepIn rt r0 trace s i u o ->
      PostNbaSettled d clocks h i (trsT s u)) ->
   exists s_init s_end,
     TrsInitAt d clocks h i0 r0 s_init /\
     EventTrace d clocks h ports s_init trace s_end /\
     EventStateFit d s_end /\
     AllDeclaredPresent d s_end /\
     AllCombConsistent d clocks h s_end /\
     FlopsMatch d s_end r_end).
Proof.
  intros d clocks Hflat Hports Hfit0 Hbc.
  pose proof (concrete_static_valid rt) as Valid.
  split.
  - intros Huniq s_init trace' s_end Hinit Het Hmap.
    destruct (trsInitAt_preserves_invariants d clocks h i0 r0 s_init Valid Huniq Hfit0 Hinit)
      as (Fit0 & Decl0 & Cons0 & Fm0 & _).
    exact (boundedCycles_eventTrace_confluence_from rt h ports r0 trace r_end s_init
      Hflat Hports Hfit0 Fit0 Decl0 Fm0 Cons0 Hbc trace' s_end Het Hmap).
  - intros Hdrain [n0 [settled0 Hms0]] Hpost.
    destruct (maskedSettle_unique_flags d clocks emptyImports n0 h i0 r0 settled0 Hms0)
      as [Huniq _].
    destruct (trsInitAt_exists d clocks h n0 i0 r0 settled0 Valid Huniq Hfit0 Hms0)
      as [s_init (Hinit & Fit0 & Decl0 & _ & Cons0 & Fm0 & _)].
    destruct (boundedCycles_eventTrace_exists_from rt h ports r0 trace r_end s_init
      Hflat Hports Hdrain Hfit0 Fit0 Decl0 Fm0 Cons0 Hbc Hpost)
      as [s_end (Het & FitE & DeclE & ConsE & FmE)].
    exists s_init, s_end.
    exact (conj Hinit (conj Het (conj FitE (conj DeclE (conj ConsE FmE))))).
Qed.

Theorem flat_cycles_event_trace_equiv rt ports f trace last :
  let d := concrete_design rt in
  let clocks := concrete_clocks rt in
  concreteOutputs rt = Done ports ->
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) f ->
  Cycles (inlineVersion rt) f trace last ->
  exists h0, forall h, h0 <= h ->
    (uniqueInputTargets d = true ->
     forall s_init trace' s_end,
       TrsInit d clocks h f s_init ->
       EventTrace d clocks h ports s_init trace' s_end ->
       map fst trace' = map fst trace ->
       trace' = trace /\
       EventStateFit d s_end /\
       AllDeclaredPresent d s_end /\
       AllCombConsistent d clocks h s_end /\
       FlopsMatch d s_end last) /\
    (ActiveDrainsAfterBlockers d clocks h ->
     PostNbaSettled d clocks h (zeroInputs d clocks) f ->
     (forall s i u o,
        CycleStepIn (inlineVersion rt) f trace s i u o ->
        PostNbaSettled d clocks h i (trsT s u)) ->
     exists s_init s_end,
       TrsInit d clocks h f s_init /\
       EventTrace d clocks h ports s_init trace s_end /\
       EventStateFit d s_end /\
       AllDeclaredPresent d s_end /\
       AllCombConsistent d clocks h s_end /\
       FlopsMatch d s_end last).
Proof.
  intros d clocks Hports Hfit0 Hcyc.
  destruct (cycles_to_boundedCycles (inlineVersion rt) f trace last Hcyc) as [h0 Hbc].
  exists h0. intros h Hle.
  exact (boundedCycles_event_trace_equiv (inlineVersion rt) h ports f trace last
    eq_refl Hports Hfit0 (Hbc h Hle)).
Qed.

Theorem flat_cycles_event_trace_equiv_at rt ports i0 f trace last :
  let d := concrete_design rt in
  let clocks := concrete_clocks rt in
  concreteOutputs rt = Done ports ->
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) f ->
  Cycles (inlineVersion rt) f trace last ->
  exists h0, forall h, h0 <= h ->
    (uniqueInputTargets d = true ->
     forall s_init trace' s_end,
       TrsInitAt d clocks h i0 f s_init ->
       EventTrace d clocks h ports s_init trace' s_end ->
       map fst trace' = map fst trace ->
       trace' = trace /\
       EventStateFit d s_end /\
       AllDeclaredPresent d s_end /\
       AllCombConsistent d clocks h s_end /\
       FlopsMatch d s_end last) /\
    (ActiveDrainsAfterBlockers d clocks h ->
     PostNbaSettled d clocks h i0 f ->
     (forall s i u o,
        CycleStepIn (inlineVersion rt) f trace s i u o ->
        PostNbaSettled d clocks h i (trsT s u)) ->
     exists s_init s_end,
       TrsInitAt d clocks h i0 f s_init /\
       EventTrace d clocks h ports s_init trace s_end /\
       EventStateFit d s_end /\
       AllDeclaredPresent d s_end /\
       AllCombConsistent d clocks h s_end /\
       FlopsMatch d s_end last).
Proof.
  intros d clocks Hports Hfit0 Hcyc.
  destruct (cycles_to_boundedCycles (inlineVersion rt) f trace last Hcyc) as [h0 Hbc].
  exists h0. intros h Hle.
  exact (boundedCycles_event_trace_equiv_at (inlineVersion rt) h ports i0 f trace last
    eq_refl Hports Hfit0 (Hbc h Hle)).
Qed.

(* ========================================================================= *)
(* 4. Hold-Closed Preconditions and Certified MTrs Multi-Cycle Equivalence   *)
(* ========================================================================= *)

Definition FlopsComplete (d : TypedDesign) (r : FlopsState) : Prop :=
  forall path owner,
    PathOwner d path owner ->
    exists node,
      descend path r = Some node /\
      forall sym,
        maskedFlopsKeyb d owner sym = true ->
        exists v, PositiveMap.find (symbolKey sym) (variables node) = Some v.

Lemma descend_trsT_preserves_keys path :
  forall r u nr,
    descend path r = Some nr ->
    exists nu,
      descend path (trsT r u) = Some nu /\
      forall k v,
        PositiveMap.find k (variables nr) = Some v ->
        exists v', PositiveMap.find k (variables nu) = Some v'.
Proof.
  induction path as [|j rest IH]; intros r u nr Hdesc; cbn [descend] in Hdesc.
  - injection Hdesc as <-. exists (trsT r u). split; [reflexivity|].
    intros k v Fv. rewrite trsT_variables.
    destruct (PositiveMap.find k (variables u)) as [vu|]; eauto.
  - destruct (child r j) as [sub_r|] eqn:Cr; [|discriminate].
    cbn [descend]. rewrite trsT_child, Cr.
    destruct (child u j) as [sub_u|] eqn:Cu.
    + exact (IH sub_r sub_u nr Hdesc).
    + exists nr. split; [exact Hdesc | intros k v Fv; eauto].
Qed.

Theorem trsT_flops_complete d r u :
  FlopsComplete d r ->
  FlopsComplete d (trsT r u).
Proof.
  intros Hcomp path owner Hpo.
  destruct (Hcomp path owner Hpo) as [nr [Hdesc Hkeys]].
  destruct (descend_trsT_preserves_keys path r u nr Hdesc) as [nu [Hdescu Hpres]].
  exists nu. split; [exact Hdescu|].
  intros sym Hkey.
  destruct (Hkeys sym Hkey) as [v Fv].
  exact (Hpres (symbolKey sym) v Fv).
Qed.

Lemma maskedFlopsComplete_sound_from d fuel :
  forall i r,
    maskedFlopsComplete d fuel i r = true ->
    forall path owner,
      Selected d i path owner ->
      exists node,
        descend path r = Some node /\
        forall sym,
          maskedFlopsKeyb d owner sym = true ->
          exists v, PositiveMap.find (symbolKey sym) (variables node) = Some v.
Proof.
  induction fuel as [|n IH]; intros i r Hc path owner Hsel.
  - cbn [maskedFlopsComplete flopsCompleteWith] in Hc. discriminate.
  - cbn [maskedFlopsComplete flopsCompleteWith] in Hc.
    destruct (entry d i) as [e|] eqn:He; [|discriminate].
    apply andb_true_iff in Hc as [Hsyms Hkids].
    inversion Hsel as [i0 | i0 e0 j rest k He0 Hinj Hsel']; subst.
    + exists r. split; [reflexivity|].
      intros sym Hkey.
      pose proof Hkey as Hkey0.
      unfold maskedFlopsKeyb, flopsKeybIndexed in Hkey0.
      apply andb_true_iff in Hkey0 as [_ Hkey0].
      rewrite symbolMap_lookup in Hkey0.
      destruct (table_lookup symbol_id_eq_dec sym (symbol_table d)) as [decl|] eqn:Hlk;
        [|discriminate].
      pose proof (table_lookup_in symbol_id_eq_dec sym (symbol_table d) decl Hlk) as Hin.
      rewrite forallb_forall in Hsyms.
      pose proof (Hsyms (sym, decl) Hin) as Hrow.
      cbn [fst] in Hrow.
      change (flopsKeybIndexed (symbolMap (symbol_table d)) (PositiveMap.empty unit)
        (edgeWrittenMap d owner) owner sym) with (maskedFlopsKeyb d owner sym) in Hrow.
      rewrite Hkey in Hrow.
      cbn [lookup enter own] in Hrow.
      destruct (PositiveMap.find (symbolKey sym) (variables r)) as [v|]; [eauto | discriminate].
    + assert (e0 = e) by congruence. subst e0.
      rewrite forallb_forall in Hkids.
      pose proof (Hkids j Hinj) as Hkid.
      destruct (child r j) as [t|] eqn:C; [|discriminate].
      destruct (IH j t Hkid rest owner Hsel') as [node [Hdesc Hvars]].
      exists node. split; [cbn [descend]; rewrite C; exact Hdesc | exact Hvars].
Qed.

Theorem maskedFlopsComplete_sound d fuel r :
  maskedFlopsComplete d fuel (rootInstance d) r = true ->
  FlopsComplete d r.
Proof.
  intros Hc path owner Hpo.
  exact (maskedFlopsComplete_sound_from d fuel (rootInstance d) r Hc path owner Hpo).
Qed.

Definition HoldClosedPre {Inputs Flops : Type}
    `{SI : StructuredState Inputs} `{SF : StructuredState Flops}
    (Pre : Inputs -> Flops -> Prop) (rt : ConcreteCycleRuntime) (h : nat) : Prop :=
  forall n i r0 u o,
    PatchFits.FlopsFit (concrete_design rt) (rtStates rt)
      (rootInstance (concrete_design rt)) r0 ->
    @Decodes Inputs Flops SI SF Pre i r0 ->
    concreteMaskedCycleRun rt n h i r0 = Done (u, o) ->
    @Decodes Inputs Flops SI SF Pre i (trsT r0 u).

Lemma holdClosedPre_defaultPre_of_complete {Inputs Flops : Type}
    `{SI : StructuredState Inputs} `{SF : StructuredState Flops}
    rt h :
  let d := concrete_design rt in
  concrete_imports rt = emptyImports ->
  (forall r df,
     @decodeState Flops SF r = Some df ->
     FlopsComplete d r) ->
  (forall r,
     PatchFits.FlopsFit d emptyEtrs (rootInstance d) r ->
     FlopsComplete d r ->
     exists df, @decodeState Flops SF r = Some df) ->
  @HoldClosedPre Inputs Flops SI SF defaultPre rt h.
Proof.
  intros d Hflat HcompOfDec Hdec n i r0 u o Hfit0 [di [ds [Hdi [Hds _]]]] Hrun.
  rewrite (rtStates_empty rt Hflat) in Hfit0.
  pose proof (flat_concreteMaskedCycleRun_flops_fit rt n h i r0 u o Hflat Hfit0 Hrun) as Hfit1.
  pose proof (trsT_flops_complete d r0 u (HcompOfDec r0 ds Hds)) as Hcomp1.
  destruct (Hdec (trsT r0 u) Hfit1 Hcomp1) as [df Hdf].
  exists di, df. exact (conj Hdi (conj Hdf I)).
Qed.

Lemma holdClosedPre_postNbaSettled {Inputs Flops : Type}
    `{SI : StructuredState Inputs} `{SF : StructuredState Flops}
    (Pre : Inputs -> Flops -> Prop) rt h m n i r0 u o :
  concrete_imports rt = emptyImports ->
  @CycleMTrsOf Inputs Flops SI SF Pre rt h m ->
  @HoldClosedPre Inputs Flops SI SF Pre rt h ->
  @Decodes Inputs Flops SI SF Pre i r0 ->
  concreteMaskedCycleRun rt n h i r0 = Done (u, o) ->
  PostNbaSettled (concrete_design rt) (concrete_clocks rt) h i (trsT r0 u).
Proof.
  intros Hflat Hcert Hhold Hdec Hrun.
  destruct (certificate_module _ _ _ _ Hcert) as [_ [_ [_ Hstep]]].
  destruct (Hstep i r0 Hdec) as [_ [_ [Hfit0 _]]].
  pose proof (Hhold n i r0 u o Hfit0 Hdec Hrun) as Hdec1.
  destruct (Hstep i (trsT r0 u) Hdec1) as [u1 [o1 [_ [[n1 Hrun1] _]]]].
  apply concreteCycleRun_exact in Hrun1
    as [_ [_ [_ [_ [settled1 [Hms1 _]]]]]].
  rewrite Hflat in Hms1.
  exists n1, settled1. exact Hms1.
Qed.

Fixpoint runMTrsTrace (m : MTrs) (r0 : FlopsState) (ins : list InputsState)
    : list (InputsState * OutputsState) * FlopsState :=
  match ins with
  | [] => ([], r0)
  | i :: rest =>
      let '(u, o) := mtrs_func m i r0 in
      let '(trace, r_end) := runMTrsTrace m (trsT r0 u) rest in
      ((i, o) :: trace, r_end)
  end.

Lemma runMTrsTrace_map_fst m :
  forall ins r0,
    map fst (fst (runMTrsTrace m r0 ins)) = ins.
Proof.
  induction ins as [|i rest IH]; intro r0; cbn [runMTrsTrace fst map]; [reflexivity|].
  destruct (mtrs_func m i r0) as [u o].
  destruct (runMTrsTrace m (trsT r0 u) rest) as [tr r_end] eqn:Etr.
  cbn [fst map]. f_equal.
  pose proof (IH (trsT r0 u)) as Hih. rewrite Etr in Hih. exact Hih.
Qed.

Inductive InputsAdmissible {Inputs Flops : Type}
    `{SI : StructuredState Inputs} `{SF : StructuredState Flops}
    (Pre : Inputs -> Flops -> Prop) (m : MTrs)
    : FlopsState -> list InputsState -> Prop :=
| IA_nil : forall r,
    InputsAdmissible Pre m r []
| IA_cons : forall r i rest,
    @Decodes Inputs Flops SI SF Pre i r ->
    InputsAdmissible Pre m (trsT r (fst (mtrs_func m i r))) rest ->
    InputsAdmissible Pre m r (i :: rest).

Lemma inputsAdmissible_defaultPre_of_complete {Inputs Flops : Type}
    `{SI : StructuredState Inputs} `{SF : StructuredState Flops}
    rt h m :
  let d := concrete_design rt in
  concrete_imports rt = emptyImports ->
  @CycleMTrsOf Inputs Flops SI SF defaultPre rt h m ->
  (forall r,
     PatchFits.FlopsFit d emptyEtrs (rootInstance d) r ->
     FlopsComplete d r ->
     exists df, @decodeState Flops SF r = Some df) ->
  forall ins r0,
    PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
    FlopsComplete d r0 ->
    Forall (fun i => exists di, @decodeState Inputs SI i = Some di) ins ->
    @InputsAdmissible Inputs Flops SI SF defaultPre m r0 ins.
Proof.
  intros d Hflat Hcert Hdec ins.
  destruct (certificate_module _ _ _ _ Hcert) as [_ [_ [_ Hstep]]].
  induction ins as [|i rest IH]; intros r0 Hfit0 Hcomp0 Hfor.
  - apply IA_nil.
  - inversion Hfor as [|? ? [di Hdi] HforRest]; subst.
    destruct (Hdec r0 Hfit0 Hcomp0) as [df Hdf].
    assert (Hdec0 : @Decodes Inputs Flops SI SF defaultPre i r0)
      by (exists di, df; exact (conj Hdi (conj Hdf I))).
    destruct (Hstep i r0 Hdec0) as [_ [_ [_ [_ [_ [_ [_ [_ Hfit1]]]]]]]].
    rewrite (rtStates_empty rt Hflat) in Hfit1.
    pose proof (trsT_flops_complete d r0 (fst (mtrs_func m i r0)) Hcomp0) as Hcomp1.
    exact (IA_cons defaultPre m r0 i rest Hdec0 (IH _ Hfit1 Hcomp1 HforRest)).
Qed.

Lemma certified_mtrs_boundedCycles {Inputs Flops : Type}
    `{SI : StructuredState Inputs} `{SF : StructuredState Flops}
    (Pre : Inputs -> Flops -> Prop) rt h m r0 ins :
  @CycleMTrsOf Inputs Flops SI SF Pre rt h m ->
  @InputsAdmissible Inputs Flops SI SF Pre m r0 ins ->
  BoundedCycles rt h r0 (fst (runMTrsTrace m r0 ins)) (snd (runMTrsTrace m r0 ins)).
Proof.
  intros Hcert Hadm.
  destruct (certificate_module _ _ _ _ Hcert) as [_ [_ [_ Hstep]]].
  induction Hadm as [r | r i rest Hdec Hadm' IH]; cbn [runMTrsTrace fst snd].
  - apply bcycles_nil.
  - destruct (Hstep i r Hdec) as [u [o [_ [Hbdc [_ [_ [Ho [Htrs _]]]]]]]].
    destruct (mtrs_func m i r) as [um om] eqn:Em.
    cbn [fst snd] in Ho, Htrs, Hadm', IH. subst om.
    rewrite Htrs in IH |- *.
    destruct (runMTrsTrace m (trsT r u) rest) as [tr r_end] eqn:Etr.
    cbn [fst snd] in IH |- *.
    exact (bcycles_cons rt h r i o u tr r_end Hbdc IH).
Qed.

Lemma certified_mtrs_cycleStepIn_postNbaSettled {Inputs Flops : Type}
    `{SI : StructuredState Inputs} `{SF : StructuredState Flops}
    (Pre : Inputs -> Flops -> Prop) rt h m r0 ins :
  concrete_imports rt = emptyImports ->
  @CycleMTrsOf Inputs Flops SI SF Pre rt h m ->
  @HoldClosedPre Inputs Flops SI SF Pre rt h ->
  @InputsAdmissible Inputs Flops SI SF Pre m r0 ins ->
  forall s i u o,
    CycleStepIn rt r0 (fst (runMTrsTrace m r0 ins)) s i u o ->
    PostNbaSettled (concrete_design rt) (concrete_clocks rt) h i (trsT s u).
Proof.
  intros Hflat Hcert Hhold Hadm.
  destruct (certificate_module _ _ _ _ Hcert) as [_ [_ [_ Hstep]]].
  induction Hadm as [r | r i0 rest Hdec Hadm' IH];
    intros s i u o Hcsi; cbn [runMTrsTrace fst] in Hcsi.
  - inversion Hcsi.
  - destruct (Hstep i0 r Hdec) as [u0 [o0 [_ [[n0 Hrun0] [_ [_ [Ho0 [Htrs0 _]]]]]]]].
    destruct (mtrs_func m i0 r) as [um om] eqn:Em.
    cbn [fst snd] in Ho0, Htrs0, Hadm', IH. subst om.
    rewrite Htrs0 in Hcsi, IH.
    destruct (runMTrsTrace m (trsT r u0) rest) as [tr r_end] eqn:Etr.
    cbn [fst] in Hcsi, IH.
    assert (Hmdc0 : MaskedDesignCycle rt i0 r u0 o0) by (exists n0, h; exact Hrun0).
    inversion Hcsi as [? ? ? ? ? Hmdc | ? ? ? u' ? ? ? ? ? Hmdc HcsiRest]; subst.
    + destruct (MaskedDesignCycle_deterministic rt i s u o u0 o Hmdc Hmdc0) as [-> _].
      exact (holdClosedPre_postNbaSettled Pre rt h m n0 i s u0 o Hflat Hcert Hhold Hdec Hrun0).
    + destruct (MaskedDesignCycle_deterministic rt i0 r u' o0 u0 o0 Hmdc Hmdc0) as [-> _].
      exact (IH s i u o HcsiRest).
Qed.

Lemma defaultPre_cycleStepIn_postNbaSettled {Inputs Flops : Type}
    `{SI : StructuredState Inputs} `{SF : StructuredState Flops}
    rt h m :
  let d := concrete_design rt in
  concrete_imports rt = emptyImports ->
  @CycleMTrsOf Inputs Flops SI SF defaultPre rt h m ->
  (forall r,
     PatchFits.FlopsFit d emptyEtrs (rootInstance d) r ->
     FlopsComplete d r ->
     exists df, @decodeState Flops SF r = Some df) ->
  forall ins r0,
    PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
    FlopsComplete d r0 ->
    Forall (fun i => exists di, @decodeState Inputs SI i = Some di) ins ->
    forall s i u o,
      CycleStepIn rt r0 (fst (runMTrsTrace m r0 ins)) s i u o ->
      PostNbaSettled d (concrete_clocks rt) h i (trsT s u).
Proof.
  intros d Hflat Hcert HdecFlops ins.
  destruct (certificate_module _ _ _ _ Hcert) as [_ [_ [_ Hstep]]].
  induction ins as [|i0 rest IH]; intros r0 Hfit0 Hcomp0 Hfor s i u o Hcsi;
    cbn [runMTrsTrace fst] in Hcsi.
  - inversion Hcsi.
  - inversion Hfor as [|? ? [di0 Hdi0] HforRest]; subst.
    destruct (HdecFlops r0 Hfit0 Hcomp0) as [df0 Hdf0].
    assert (Hdec0 : @Decodes Inputs Flops SI SF defaultPre i0 r0)
      by (exists di0, df0; exact (conj Hdi0 (conj Hdf0 I))).
    destruct (Hstep i0 r0 Hdec0) as [u0 [o0 [_ [[n0 Hrun0] [_ [_ [Ho0 [Htrs0 Hfit1]]]]]]]].
    rewrite (rtStates_empty rt Hflat) in Hfit1.
    destruct (mtrs_func m i0 r0) as [um om] eqn:Em.
    cbn [fst snd] in Ho0, Htrs0, Hfit1. subst om.
    rewrite Htrs0 in Hcsi, Hfit1.
    destruct (runMTrsTrace m (trsT r0 u0) rest) as [tr r_end] eqn:Etr.
    cbn [fst] in Hcsi.
    assert (Hmdc0 : MaskedDesignCycle rt i0 r0 u0 o0) by (exists n0, h; exact Hrun0).
    pose proof (trsT_flops_complete d r0 u0 Hcomp0) as Hcomp1.
    inversion Hcsi as [? ? ? ? ? Hmdc | ? ? ? u' ? ? ? ? ? Hmdc HcsiRest]; subst.
    + destruct (MaskedDesignCycle_deterministic rt i s u o u0 o Hmdc Hmdc0) as [-> _].
      destruct (HdecFlops (trsT s u0) Hfit1 Hcomp1) as [df1 Hdf1].
      assert (Hdec1 : @Decodes Inputs Flops SI SF defaultPre i (trsT s u0))
        by (exists di0, df1; exact (conj Hdi0 (conj Hdf1 I))).
      destruct (Hstep i (trsT s u0) Hdec1) as [u1 [o1 [_ [[n1 Hrun1] _]]]].
      apply concreteCycleRun_exact in Hrun1
        as [_ [_ [_ [_ [settled1 [Hms1 _]]]]]].
      rewrite Hflat in Hms1.
      exists n1, settled1. exact Hms1.
    + destruct (MaskedDesignCycle_deterministic rt i0 r0 u' o0 u0 o0 Hmdc Hmdc0) as [-> _].
      apply (IH (trsT r0 u0) Hfit1 Hcomp1 HforRest s i u o).
      rewrite Etr. exact HcsiRest.
Qed.

Theorem certified_mtrs_event_trace_equiv_general {Inputs Flops : Type}
    `{SI : StructuredState Inputs} `{SF : StructuredState Flops}
    (Pre : Inputs -> Flops -> Prop) rt h m r0 ins :
  let d := concrete_design rt in
  let clocks := concrete_clocks rt in
  let ports := mtrs_outputs m in
  let trace := fst (runMTrsTrace m r0 ins) in
  let r_end := snd (runMTrsTrace m r0 ins) in
  concrete_imports rt = emptyImports ->
  @CycleMTrsOf Inputs Flops SI SF Pre rt h m ->
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  @InputsAdmissible Inputs Flops SI SF Pre m r0 ins ->
  forall h', h <= h' ->
    (* Unconditional multi-cycle observational confluence *)
    (uniqueInputTargets d = true ->
     forall s_init trace' s_end,
       TrsInit d clocks h' r0 s_init ->
       EventTrace d clocks h' ports s_init trace' s_end ->
       map fst trace' = ins ->
       trace' = trace /\
       EventStateFit d s_end /\
       AllDeclaredPresent d s_end /\
       AllCombConsistent d clocks h' s_end /\
       FlopsMatch d s_end r_end) /\
    (* Conditional multi-cycle existence (zero per-cycle PostNbaSettled premise) *)
    (@HoldClosedPre Inputs Flops SI SF Pre rt h ->
     ActiveDrainsAfterBlockers d clocks h' ->
     PostNbaSettled d clocks h' (zeroInputs d clocks) r0 ->
     exists s_init s_end,
       TrsInit d clocks h' r0 s_init /\
       EventTrace d clocks h' ports s_init trace s_end /\
       EventStateFit d s_end /\
       AllDeclaredPresent d s_end /\
       AllCombConsistent d clocks h' s_end /\
       FlopsMatch d s_end r_end).
Proof.
  intros d clocks ports trace r_end Hflat Hcert Hfit0 Hadm h' Hle.
  pose proof (proj1 (proj2 (certificate_module _ _ _ _ Hcert))) as Hports.
  pose proof (boundedCycles_height rt h h' r0 trace r_end Hle
    (certified_mtrs_boundedCycles Pre rt h m r0 ins Hcert Hadm)) as Hbc.
  destruct (boundedCycles_event_trace_equiv rt h' ports r0 trace r_end Hflat Hports Hfit0 Hbc)
    as [Hconf Hex].
  split.
  - intros Huniq s_init trace' s_end Hinit Het Hmap.
    apply (Hconf Huniq s_init trace' s_end Hinit Het).
    unfold trace. rewrite runMTrsTrace_map_fst. exact Hmap.
  - intros Hhold Hdrain HinitSettle.
    pose proof (certified_mtrs_cycleStepIn_postNbaSettled Pre rt h m r0 ins Hflat Hcert Hhold Hadm) as Hpost.
    apply (Hex Hdrain HinitSettle).
    intros s i u o Hcsi.
    exact (postNbaSettled_height d clocks h h' i (trsT s u) Hle (Hpost s i u o Hcsi)).
Qed.

Theorem certified_mtrs_event_trace_equiv_general_at {Inputs Flops : Type}
    `{SI : StructuredState Inputs} `{SF : StructuredState Flops}
    (Pre : Inputs -> Flops -> Prop) rt h m i0 r0 ins :
  let d := concrete_design rt in
  let clocks := concrete_clocks rt in
  let ports := mtrs_outputs m in
  let trace := fst (runMTrsTrace m r0 ins) in
  let r_end := snd (runMTrsTrace m r0 ins) in
  concrete_imports rt = emptyImports ->
  @CycleMTrsOf Inputs Flops SI SF Pre rt h m ->
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  @InputsAdmissible Inputs Flops SI SF Pre m r0 ins ->
  forall h', h <= h' ->
    (* Unconditional multi-cycle observational confluence *)
    (uniqueInputTargets d = true ->
     forall s_init trace' s_end,
       TrsInitAt d clocks h' i0 r0 s_init ->
       EventTrace d clocks h' ports s_init trace' s_end ->
       map fst trace' = ins ->
       trace' = trace /\
       EventStateFit d s_end /\
       AllDeclaredPresent d s_end /\
       AllCombConsistent d clocks h' s_end /\
       FlopsMatch d s_end r_end) /\
    (* Conditional multi-cycle existence (zero per-cycle PostNbaSettled premise) *)
    (@HoldClosedPre Inputs Flops SI SF Pre rt h ->
     ActiveDrainsAfterBlockers d clocks h' ->
     PostNbaSettled d clocks h' i0 r0 ->
     exists s_init s_end,
       TrsInitAt d clocks h' i0 r0 s_init /\
       EventTrace d clocks h' ports s_init trace s_end /\
       EventStateFit d s_end /\
       AllDeclaredPresent d s_end /\
       AllCombConsistent d clocks h' s_end /\
       FlopsMatch d s_end r_end).
Proof.
  intros d clocks ports trace r_end Hflat Hcert Hfit0 Hadm h' Hle.
  pose proof (proj1 (proj2 (certificate_module _ _ _ _ Hcert))) as Hports.
  pose proof (boundedCycles_height rt h h' r0 trace r_end Hle
    (certified_mtrs_boundedCycles Pre rt h m r0 ins Hcert Hadm)) as Hbc.
  destruct (boundedCycles_event_trace_equiv_at rt h' ports i0 r0 trace r_end Hflat Hports Hfit0 Hbc)
    as [Hconf Hex].
  split.
  - intros Huniq s_init trace' s_end Hinit Het Hmap.
    apply (Hconf Huniq s_init trace' s_end Hinit Het).
    unfold trace. rewrite runMTrsTrace_map_fst. exact Hmap.
  - intros Hhold Hdrain HinitSettle.
    pose proof (certified_mtrs_cycleStepIn_postNbaSettled Pre rt h m r0 ins Hflat Hcert Hhold Hadm) as Hpost.
    apply (Hex Hdrain HinitSettle).
    intros s i u o Hcsi.
    exact (postNbaSettled_height d clocks h h' i (trsT s u) Hle (Hpost s i u o Hcsi)).
Qed.

Theorem certified_mtrs_event_trace_equiv {Inputs Flops : Type}
    `{SI : StructuredState Inputs} `{SF : StructuredState Flops}
    (Pre : Inputs -> Flops -> Prop) rt h m r0 ins :
  let d := concrete_design rt in
  let clocks := concrete_clocks rt in
  let ports := mtrs_outputs m in
  let trace := fst (runMTrsTrace m r0 ins) in
  let r_end := snd (runMTrsTrace m r0 ins) in
  concrete_imports rt = emptyImports ->
  @CycleMTrsOf Inputs Flops SI SF Pre rt h m ->
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  @InputsAdmissible Inputs Flops SI SF Pre m r0 ins ->
  forall h', h <= h' ->
    (* Unconditional multi-cycle observational confluence *)
    (uniqueInputTargets d = true ->
     forall s_init trace' s_end,
       TrsInit d clocks h' r0 s_init ->
       EventTrace d clocks h' ports s_init trace' s_end ->
       map fst trace' = ins ->
       trace' = trace /\
       EventStateFit d s_end /\
       AllDeclaredPresent d s_end /\
       AllCombConsistent d clocks h' s_end /\
       FlopsMatch d s_end r_end) /\
    (* Conditional multi-cycle existence (zero PostNbaSettled premise) *)
    (@HoldClosedPre Inputs Flops SI SF Pre rt h ->
     @Decodes Inputs Flops SI SF Pre (zeroInputs d clocks) r0 ->
     ActiveDrainsAfterBlockers d clocks h' ->
     exists s_init s_end,
       TrsInit d clocks h' r0 s_init /\
       EventTrace d clocks h' ports s_init trace s_end /\
       EventStateFit d s_end /\
       AllDeclaredPresent d s_end /\
       AllCombConsistent d clocks h' s_end /\
       FlopsMatch d s_end r_end).
Proof.
  intros d clocks ports trace r_end Hflat Hcert Hfit0 Hadm h' Hle.
  destruct (certified_mtrs_event_trace_equiv_general Pre rt h m r0 ins
    Hflat Hcert Hfit0 Hadm h' Hle) as [Hconf Hex].
  split; [exact Hconf|].
  intros Hhold Hdec0 Hdrain.
  destruct (certificate_module _ _ _ _ Hcert) as [_ [_ [_ Hstep]]].
  destruct (Hstep (zeroInputs d clocks) r0 Hdec0) as [u0 [o0 [_ [[n0 Hrun0] _]]]].
  apply concreteCycleRun_exact in Hrun0 as [_ [_ [_ [_ [settled0 [Hms0 _]]]]]].
  rewrite Hflat in Hms0.
  assert (HinitSettle : PostNbaSettled d clocks h' (zeroInputs d clocks) r0)
    by exact (postNbaSettled_height d clocks h h' (zeroInputs d clocks) r0 Hle
                (ex_intro _ n0 (ex_intro _ settled0 Hms0))).
  exact (Hex Hhold Hdrain HinitSettle).
Qed.

Theorem certified_mtrs_event_trace_equiv_at {Inputs Flops : Type}
    `{SI : StructuredState Inputs} `{SF : StructuredState Flops}
    (Pre : Inputs -> Flops -> Prop) rt h m i0 r0 ins :
  let d := concrete_design rt in
  let clocks := concrete_clocks rt in
  let ports := mtrs_outputs m in
  let trace := fst (runMTrsTrace m r0 ins) in
  let r_end := snd (runMTrsTrace m r0 ins) in
  concrete_imports rt = emptyImports ->
  @CycleMTrsOf Inputs Flops SI SF Pre rt h m ->
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  @InputsAdmissible Inputs Flops SI SF Pre m r0 ins ->
  forall h', h <= h' ->
    (* Unconditional multi-cycle observational confluence *)
    (uniqueInputTargets d = true ->
     forall s_init trace' s_end,
       TrsInitAt d clocks h' i0 r0 s_init ->
       EventTrace d clocks h' ports s_init trace' s_end ->
       map fst trace' = ins ->
       trace' = trace /\
       EventStateFit d s_end /\
       AllDeclaredPresent d s_end /\
       AllCombConsistent d clocks h' s_end /\
       FlopsMatch d s_end r_end) /\
    (* Conditional multi-cycle existence (zero PostNbaSettled premise) *)
    (@HoldClosedPre Inputs Flops SI SF Pre rt h ->
     @Decodes Inputs Flops SI SF Pre i0 r0 ->
     ActiveDrainsAfterBlockers d clocks h' ->
     exists s_init s_end,
       TrsInitAt d clocks h' i0 r0 s_init /\
       EventTrace d clocks h' ports s_init trace s_end /\
       EventStateFit d s_end /\
       AllDeclaredPresent d s_end /\
       AllCombConsistent d clocks h' s_end /\
       FlopsMatch d s_end r_end).
Proof.
  intros d clocks ports trace r_end Hflat Hcert Hfit0 Hadm h' Hle.
  destruct (certified_mtrs_event_trace_equiv_general_at Pre rt h m i0 r0 ins
    Hflat Hcert Hfit0 Hadm h' Hle) as [Hconf Hex].
  split; [exact Hconf|].
  intros Hhold Hdec0 Hdrain.
  destruct (certificate_module _ _ _ _ Hcert) as [_ [_ [_ Hstep]]].
  destruct (Hstep i0 r0 Hdec0) as [u0 [o0 [_ [[n0 Hrun0] _]]]].
  apply concreteCycleRun_exact in Hrun0 as [_ [_ [_ [_ [settled0 [Hms0 _]]]]]].
  rewrite Hflat in Hms0.
  assert (HinitSettle : PostNbaSettled d clocks h' i0 r0)
    by exact (postNbaSettled_height d clocks h h' i0 r0 Hle
                (ex_intro _ n0 (ex_intro _ settled0 Hms0))).
  exact (Hex Hhold Hdrain HinitSettle).
Qed.

Theorem certified_mtrs_defaultPre_event_trace_equiv {Inputs Flops : Type}
    `{SI : StructuredState Inputs} `{SF : StructuredState Flops}
    rt h m r0 ins :
  let d := concrete_design rt in
  let clocks := concrete_clocks rt in
  let ports := mtrs_outputs m in
  let trace := fst (runMTrsTrace m r0 ins) in
  let r_end := snd (runMTrsTrace m r0 ins) in
  concrete_imports rt = emptyImports ->
  @CycleMTrsOf Inputs Flops SI SF defaultPre rt h m ->
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  FlopsComplete d r0 ->
  (forall r,
     PatchFits.FlopsFit d emptyEtrs (rootInstance d) r ->
     FlopsComplete d r ->
     exists df, @decodeState Flops SF r = Some df) ->
  Forall (fun i => exists di, @decodeState Inputs SI i = Some di) ins ->
  forall h', h <= h' ->
    (* Unconditional multi-cycle observational confluence *)
    (uniqueInputTargets d = true ->
     forall s_init trace' s_end,
       TrsInit d clocks h' r0 s_init ->
       EventTrace d clocks h' ports s_init trace' s_end ->
       map fst trace' = ins ->
       trace' = trace /\
       EventStateFit d s_end /\
       AllDeclaredPresent d s_end /\
       AllCombConsistent d clocks h' s_end /\
       FlopsMatch d s_end r_end) /\
    (* Conditional multi-cycle existence (zero PostNbaSettled premise) *)
    ((exists di, @decodeState Inputs SI (zeroInputs d clocks) = Some di) ->
     ActiveDrainsAfterBlockers d clocks h' ->
     exists s_init s_end,
       TrsInit d clocks h' r0 s_init /\
       EventTrace d clocks h' ports s_init trace s_end /\
       EventStateFit d s_end /\
       AllDeclaredPresent d s_end /\
       AllCombConsistent d clocks h' s_end /\
       FlopsMatch d s_end r_end).
Proof.
  intros d clocks ports trace r_end Hflat Hcert Hfit0 Hcomp0 HdecFlops Hins h' Hle.
  pose proof (proj1 (proj2 (certificate_module _ _ _ _ Hcert))) as Hports.
  pose proof (inputsAdmissible_defaultPre_of_complete rt h m Hflat Hcert HdecFlops ins r0 Hfit0 Hcomp0 Hins) as Hadm.
  pose proof (boundedCycles_height rt h h' r0 trace r_end Hle
    (certified_mtrs_boundedCycles defaultPre rt h m r0 ins Hcert Hadm)) as Hbc.
  destruct (boundedCycles_event_trace_equiv rt h' ports r0 trace r_end Hflat Hports Hfit0 Hbc)
    as [Hconf Hex].
  split.
  - intros Huniq s_init trace' s_end Hinit Het Hmap.
    apply (Hconf Huniq s_init trace' s_end Hinit Het).
    unfold trace. rewrite runMTrsTrace_map_fst. exact Hmap.
  - intros [di0 Hdi0] Hdrain.
    destruct (HdecFlops r0 Hfit0 Hcomp0) as [df0 Hdf0].
    assert (Hdec0 : @Decodes Inputs Flops SI SF defaultPre (zeroInputs d clocks) r0)
      by (exists di0, df0; exact (conj Hdi0 (conj Hdf0 I))).
    destruct (certificate_module _ _ _ _ Hcert) as [_ [_ [_ Hstep]]].
    destruct (Hstep (zeroInputs d clocks) r0 Hdec0) as [u0 [o0 [_ [[n0 Hrun0] _]]]].
    apply concreteCycleRun_exact in Hrun0 as [_ [_ [_ [_ [settled0 [Hms0 _]]]]]].
    rewrite Hflat in Hms0.
    assert (HinitSettle : PostNbaSettled d clocks h' (zeroInputs d clocks) r0)
      by exact (postNbaSettled_height d clocks h h' (zeroInputs d clocks) r0 Hle
                  (ex_intro _ n0 (ex_intro _ settled0 Hms0))).
    pose proof (defaultPre_cycleStepIn_postNbaSettled rt h m Hflat Hcert HdecFlops ins r0 Hfit0 Hcomp0 Hins) as Hpost.
    apply (Hex Hdrain HinitSettle).
    intros s i u o Hcsi.
    exact (postNbaSettled_height d clocks h h' i (trsT s u) Hle (Hpost s i u o Hcsi)).
Qed.

Theorem certified_mtrs_defaultPre_event_trace_equiv_at {Inputs Flops : Type}
    `{SI : StructuredState Inputs} `{SF : StructuredState Flops}
    rt h m i0 r0 ins :
  let d := concrete_design rt in
  let clocks := concrete_clocks rt in
  let ports := mtrs_outputs m in
  let trace := fst (runMTrsTrace m r0 ins) in
  let r_end := snd (runMTrsTrace m r0 ins) in
  concrete_imports rt = emptyImports ->
  @CycleMTrsOf Inputs Flops SI SF defaultPre rt h m ->
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  FlopsComplete d r0 ->
  (forall r,
     PatchFits.FlopsFit d emptyEtrs (rootInstance d) r ->
     FlopsComplete d r ->
     exists df, @decodeState Flops SF r = Some df) ->
  Forall (fun i => exists di, @decodeState Inputs SI i = Some di) ins ->
  forall h', h <= h' ->
    (* Unconditional multi-cycle observational confluence *)
    (uniqueInputTargets d = true ->
     forall s_init trace' s_end,
       TrsInitAt d clocks h' i0 r0 s_init ->
       EventTrace d clocks h' ports s_init trace' s_end ->
       map fst trace' = ins ->
       trace' = trace /\
       EventStateFit d s_end /\
       AllDeclaredPresent d s_end /\
       AllCombConsistent d clocks h' s_end /\
       FlopsMatch d s_end r_end) /\
    (* Conditional multi-cycle existence (zero PostNbaSettled premise) *)
    ((exists di, @decodeState Inputs SI i0 = Some di) ->
     ActiveDrainsAfterBlockers d clocks h' ->
     exists s_init s_end,
       TrsInitAt d clocks h' i0 r0 s_init /\
       EventTrace d clocks h' ports s_init trace s_end /\
       EventStateFit d s_end /\
       AllDeclaredPresent d s_end /\
       AllCombConsistent d clocks h' s_end /\
       FlopsMatch d s_end r_end).
Proof.
  intros d clocks ports trace r_end Hflat Hcert Hfit0 Hcomp0 HdecFlops Hins h' Hle.
  pose proof (proj1 (proj2 (certificate_module _ _ _ _ Hcert))) as Hports.
  pose proof (inputsAdmissible_defaultPre_of_complete rt h m Hflat Hcert HdecFlops ins r0 Hfit0 Hcomp0 Hins) as Hadm.
  pose proof (boundedCycles_height rt h h' r0 trace r_end Hle
    (certified_mtrs_boundedCycles defaultPre rt h m r0 ins Hcert Hadm)) as Hbc.
  destruct (boundedCycles_event_trace_equiv_at rt h' ports i0 r0 trace r_end Hflat Hports Hfit0 Hbc)
    as [Hconf Hex].
  split.
  - intros Huniq s_init trace' s_end Hinit Het Hmap.
    apply (Hconf Huniq s_init trace' s_end Hinit Het).
    unfold trace. rewrite runMTrsTrace_map_fst. exact Hmap.
  - intros [di0 Hdi0] Hdrain.
    destruct (HdecFlops r0 Hfit0 Hcomp0) as [df0 Hdf0].
    assert (Hdec0 : @Decodes Inputs Flops SI SF defaultPre i0 r0)
      by (exists di0, df0; exact (conj Hdi0 (conj Hdf0 I))).
    destruct (certificate_module _ _ _ _ Hcert) as [_ [_ [_ Hstep]]].
    destruct (Hstep i0 r0 Hdec0) as [u0 [o0 [_ [[n0 Hrun0] _]]]].
    apply concreteCycleRun_exact in Hrun0 as [_ [_ [_ [_ [settled0 [Hms0 _]]]]]].
    rewrite Hflat in Hms0.
    assert (HinitSettle : PostNbaSettled d clocks h' i0 r0)
      by exact (postNbaSettled_height d clocks h h' i0 r0 Hle
                  (ex_intro _ n0 (ex_intro _ settled0 Hms0))).
    pose proof (defaultPre_cycleStepIn_postNbaSettled rt h m Hflat Hcert HdecFlops ins r0 Hfit0 Hcomp0 Hins) as Hpost.
    apply (Hex Hdrain HinitSettle).
    intros s i u o Hcsi.
    exact (postNbaSettled_height d clocks h h' i (trsT s u) Hle (Hpost s i u o Hcsi)).
Qed.

(* ========================================================================= *)
(* 5. Stage 3B Modular Black-Box Event Equivalence                           *)
(* ========================================================================= *)

Theorem blackbox_cycle_event_equivalence rt spec n h i b f u o ports s_prev :
  let d := concrete_design rt in
  let clocks := concrete_clocks rt in
  CertifiedCut rt spec ->
  ParentIso rt spec b f ->
  CausalCut rt spec i b f ->
  concreteOutputs rt = Done ports ->
  concreteMaskedCycleRun (inlineVersion rt) n h i f = Done (u, o) ->
  EventStateFit d s_prev ->
  AllDeclaredPresent d s_prev ->
  FlopsMatch d s_prev f ->
  AllCombConsistent d clocks h s_prev ->
  exists v settled,
    MaskedDesignCycle rt i b v o /\
    ParentIso rt spec (trsT b v) (trsT f u) /\
    maskedSettle d clocks emptyImports n h i f = Done settled /\
    (* Unconditional TrsI existence *)
    (exists s_mid,
       TrsI d clocks h i s_prev s_mid /\
       EventStateFit d s_mid /\
       AllDeclaredPresent d s_mid /\
       StateMatches d settled s_mid /\
       extractOutputs ports s_mid = Done o /\
       AllCombConsistent d clocks h s_mid /\
       FlopsMatch d s_mid f /\
       InputsMatch d clocks s_mid i) /\
    (* Unconditional TrsI observational confluence *)
    (forall s_mid,
       TrsI d clocks h i s_prev s_mid ->
       EventStateFit d s_mid /\
       AllDeclaredPresent d s_mid /\
       StateMatches d settled s_mid /\
       extractOutputs ports s_mid = Done o /\
       AllCombConsistent d clocks h s_mid /\
       FlopsMatch d s_mid f /\
       InputsMatch d clocks s_mid i) /\
    (* Unconditional TrsC observational confluence *)
    (forall s_mid s_next,
       TrsI d clocks h i s_prev s_mid ->
       TrsC d clocks h s_mid s_next ->
       EventStateFit d s_next /\
       AllDeclaredPresent d s_next /\
       AllCombConsistent d clocks h s_next /\
       FlopsMatch d s_next (trsT f u) /\
       InputsMatch d clocks s_next i /\
       (forall n1 settled1,
          maskedSettle d clocks emptyImports n1 h i (trsT f u) = Done settled1 ->
          StateMatches d settled1 s_next)) /\
    (* Conditional TrsI ; TrsC existence *)
    (ActiveDrainsAfterBlockers d clocks h ->
     PostNbaSettled d clocks h i (trsT f u) ->
     exists s_mid s_next,
       TrsI d clocks h i s_prev s_mid /\
       extractOutputs ports s_mid = Done o /\
       TrsC d clocks h s_mid s_next /\
       EventStateFit d s_next /\
       AllDeclaredPresent d s_next /\
       AllCombConsistent d clocks h s_next /\
       FlopsMatch d s_next (trsT f u) /\
       InputsMatch d clocks s_next i /\
       (forall n1 settled1,
          maskedSettle d clocks emptyImports n1 h i (trsT f u) = Done settled1 ->
          StateMatches d settled1 s_next)).
Proof.
  intros d clocks Cert Iso Causal Hports Hrun FitPrev DeclPrev FmPrev ConsPrev.
  assert (Hmdc : MaskedDesignCycle (inlineVersion rt) i f u o) by (exists n, h; exact Hrun).
  destruct (blackbox_cycle rt spec i b f u o Cert Iso Causal Hmdc) as [v [Hbox HnextIso]].
  destruct Iso as [_ [HfitF _]].
  destruct (cycle_event_equivalence (inlineVersion rt) n h i f u o ports s_prev
    eq_refl Hports Hrun HfitF FitPrev DeclPrev FmPrev ConsPrev)
    as [settled (Hms & HtrsI_ex & HtrsI_conf & HtrsC_conf & HtrsC_ex)].
  exists v, settled.
  exact (conj Hbox (conj HnextIso (conj Hms (conj HtrsI_ex (conj HtrsI_conf (conj HtrsC_conf HtrsC_ex)))))).
Qed.

Theorem blackbox_step_event_equivalence rt spec i b f u o ports :
  let d := concrete_design rt in
  let clocks := concrete_clocks rt in
  CertifiedCut rt spec ->
  ParentIso rt spec b f ->
  CausalCut rt spec i b f ->
  concreteOutputs rt = Done ports ->
  MaskedDesignCycle (inlineVersion rt) i f u o ->
  exists v h0,
    MaskedDesignCycle rt i b v o /\
    ParentIso rt spec (trsT b v) (trsT f u) /\
    forall h, h0 <= h ->
      forall s_prev,
        EventStateFit d s_prev ->
        AllDeclaredPresent d s_prev ->
        FlopsMatch d s_prev f ->
        AllCombConsistent d clocks h s_prev ->
        (* Unconditional TrsI existence *)
        (exists s_mid,
           TrsI d clocks h i s_prev s_mid /\
           EventStateFit d s_mid /\
           AllDeclaredPresent d s_mid /\
           extractOutputs ports s_mid = Done o /\
           AllCombConsistent d clocks h s_mid /\
           FlopsMatch d s_mid f /\
           InputsMatch d clocks s_mid i) /\
        (* Unconditional TrsI observational confluence *)
        (forall s_mid,
           TrsI d clocks h i s_prev s_mid ->
           EventStateFit d s_mid /\
           AllDeclaredPresent d s_mid /\
           extractOutputs ports s_mid = Done o /\
           AllCombConsistent d clocks h s_mid /\
           FlopsMatch d s_mid f /\
           InputsMatch d clocks s_mid i) /\
        (* Unconditional TrsC observational confluence *)
        (forall s_mid s_next,
           TrsI d clocks h i s_prev s_mid ->
           TrsC d clocks h s_mid s_next ->
           EventStateFit d s_next /\
           AllDeclaredPresent d s_next /\
           AllCombConsistent d clocks h s_next /\
           FlopsMatch d s_next (trsT f u) /\
           InputsMatch d clocks s_next i) /\
        (* Conditional TrsI ; TrsC existence *)
        (ActiveDrainsAfterBlockers d clocks h ->
         PostNbaSettled d clocks h i (trsT f u) ->
         exists s_mid s_next,
           TrsI d clocks h i s_prev s_mid /\
           extractOutputs ports s_mid = Done o /\
           TrsC d clocks h s_mid s_next /\
           EventStateFit d s_next /\
           AllDeclaredPresent d s_next /\
           AllCombConsistent d clocks h s_next /\
           FlopsMatch d s_next (trsT f u) /\
           InputsMatch d clocks s_next i).
Proof.
  intros d clocks Cert Iso Causal Hports Hmdc.
  destruct (blackbox_cycle rt spec i b f u o Cert Iso Causal Hmdc) as [v [Hbox HnextIso]].
  destruct Iso as [_ [HfitF _]].
  destruct Hmdc as [n [h0 Hrun0]].
  exists v, h0. split; [exact Hbox|]. split; [exact HnextIso|].
  intros h Hle s_prev FitPrev DeclPrev FmPrev ConsPrev.
  pose proof (concreteMaskedCycleRun_height (inlineVersion rt) n h0 h i f (u, o) Hle Hrun0) as Hrun.
  destruct (cycle_event_equivalence (inlineVersion rt) n h i f u o ports s_prev
    eq_refl Hports Hrun HfitF FitPrev DeclPrev FmPrev ConsPrev)
    as [settled [_ (HtrsI_ex & HtrsI_conf & HtrsC_conf & HtrsC_ex)]].
  split; [|split; [|split]].
  - destruct HtrsI_ex as [s_mid (Hi & FitM & DeclM & _ & OutM & ConsM & FmM & ImM)].
    exists s_mid. exact (conj Hi (conj FitM (conj DeclM (conj OutM (conj ConsM (conj FmM ImM)))))).
  - intros s_mid Hi.
    destruct (HtrsI_conf s_mid Hi) as (FitM & DeclM & _ & OutM & ConsM & FmM & ImM).
    exact (conj FitM (conj DeclM (conj OutM (conj ConsM (conj FmM ImM))))).
  - intros s_mid s_next Hi Hc.
    destruct (HtrsC_conf s_mid s_next Hi Hc) as (FitN & DeclN & ConsN & FmN & ImN & _).
    exact (conj FitN (conj DeclN (conj ConsN (conj FmN ImN)))).
  - intros Hdrain Hpost.
    destruct (HtrsC_ex Hdrain Hpost) as [s_mid [s_next (Hi & OutM & Hc & FitN & DeclN & ConsN & FmN & ImN & _)]].
    exists s_mid, s_next.
    exact (conj Hi (conj OutM (conj Hc (conj FitN (conj DeclN (conj ConsN (conj FmN ImN))))))).
Qed.

Theorem blackbox_event_equivalence rt spec i b f u o ports s_prev :
  let d := concrete_design rt in
  let clocks := concrete_clocks rt in
  CertifiedCut rt spec ->
  ParentIso rt spec b f ->
  CausalCut rt spec i b f ->
  concreteOutputs rt = Done ports ->
  MaskedDesignCycle (inlineVersion rt) i f u o ->
  EventStateFit d s_prev ->
  AllDeclaredPresent d s_prev ->
  FlopsMatch d s_prev f ->
  exists v h0,
    MaskedDesignCycle rt i b v o /\
    ParentIso rt spec (trsT b v) (trsT f u) /\
    forall h, h0 <= h ->
      AllCombConsistent d clocks h s_prev ->
      (* Unconditional TrsI existence *)
      (exists s_mid,
         TrsI d clocks h i s_prev s_mid /\
         EventStateFit d s_mid /\
         AllDeclaredPresent d s_mid /\
         extractOutputs ports s_mid = Done o /\
         AllCombConsistent d clocks h s_mid /\
         FlopsMatch d s_mid f /\
         InputsMatch d clocks s_mid i) /\
      (* Unconditional TrsI observational confluence *)
      (forall s_mid,
         TrsI d clocks h i s_prev s_mid ->
         EventStateFit d s_mid /\
         AllDeclaredPresent d s_mid /\
         extractOutputs ports s_mid = Done o /\
         AllCombConsistent d clocks h s_mid /\
         FlopsMatch d s_mid f /\
         InputsMatch d clocks s_mid i) /\
      (* Unconditional TrsC observational confluence *)
      (forall s_mid s_next,
         TrsI d clocks h i s_prev s_mid ->
         TrsC d clocks h s_mid s_next ->
         EventStateFit d s_next /\
         AllDeclaredPresent d s_next /\
         AllCombConsistent d clocks h s_next /\
         FlopsMatch d s_next (trsT f u) /\
         InputsMatch d clocks s_next i) /\
      (* Conditional TrsI ; TrsC existence *)
      (ActiveDrainsAfterBlockers d clocks h ->
       PostNbaSettled d clocks h i (trsT f u) ->
       exists s_mid s_next,
         TrsI d clocks h i s_prev s_mid /\
         extractOutputs ports s_mid = Done o /\
         TrsC d clocks h s_mid s_next /\
         EventStateFit d s_next /\
         AllDeclaredPresent d s_next /\
         AllCombConsistent d clocks h s_next /\
         FlopsMatch d s_next (trsT f u) /\
         InputsMatch d clocks s_next i).
Proof.
  intros d clocks Cert Iso Causal Hports Hmdc FitPrev DeclPrev FmPrev.
  destruct (blackbox_step_event_equivalence rt spec i b f u o ports Cert Iso Causal Hports Hmdc)
    as [v [h0 [Hbox [HnextIso Hstep]]]].
  exists v, h0. split; [exact Hbox | split; [exact HnextIso |]].
  intros h Hle ConsPrev.
  exact (Hstep h Hle s_prev FitPrev DeclPrev FmPrev ConsPrev).
Qed.

Theorem blackbox_event_trace_equiv rt spec ports trace b f last :
  let d := concrete_design rt in
  let clocks := concrete_clocks rt in
  CertifiedCut rt spec ->
  concreteOutputs rt = Done ports ->
  Cycles (inlineVersion rt) f trace last ->
  (forall i o b0 s0,
     In (i, o) trace ->
     ParentIso rt spec b0 s0 ->
     (exists u, MaskedDesignCycle (inlineVersion rt) i s0 u o) ->
     CausalCut rt spec i b0 s0) ->
  ParentIso rt spec b f ->
  exists final h0,
    Cycles rt b trace final /\
    ParentIso rt spec final last /\
    forall h, h0 <= h ->
      (* Unconditional multi-cycle observational confluence *)
      (uniqueInputTargets d = true ->
       forall s_init trace' s_end,
         TrsInit d clocks h f s_init ->
         EventTrace d clocks h ports s_init trace' s_end ->
         map fst trace' = map fst trace ->
         trace' = trace /\
         EventStateFit d s_end /\
         AllDeclaredPresent d s_end /\
         AllCombConsistent d clocks h s_end /\
         FlopsMatch d s_end last) /\
      (* Conditional multi-cycle existence *)
      (ActiveDrainsAfterBlockers d clocks h ->
       PostNbaSettled d clocks h (zeroInputs d clocks) f ->
       (forall s i u o,
          CycleStepIn (inlineVersion rt) f trace s i u o ->
          PostNbaSettled d clocks h i (trsT s u)) ->
       exists s_init s_end,
         TrsInit d clocks h f s_init /\
         EventTrace d clocks h ports s_init trace s_end /\
         EventStateFit d s_end /\
         AllDeclaredPresent d s_end /\
         AllCombConsistent d clocks h s_end /\
         FlopsMatch d s_end last).
Proof.
  intros d clocks Cert Hports Hcyc Hsafe Iso0.
  destruct (blackbox_cycles rt spec trace f last Cert Hcyc Hsafe b Iso0)
    as [final [HboxCyc HfinalIso]].
  destruct Iso0 as [_ [HfitF _]].
  destruct (flat_cycles_event_trace_equiv rt ports f trace last Hports HfitF Hcyc)
    as [h0 Hev].
  exists final, h0.
  exact (conj HboxCyc (conj HfinalIso Hev)).
Qed.

Theorem blackbox_cycles_event_trace_equiv_at rt spec ports trace i0 b f last :
  let d := concrete_design rt in
  let clocks := concrete_clocks rt in
  CertifiedCut rt spec ->
  concreteOutputs rt = Done ports ->
  Cycles (inlineVersion rt) f trace last ->
  (forall i o b0 s0,
     In (i, o) trace ->
     ParentIso rt spec b0 s0 ->
     (exists u, MaskedDesignCycle (inlineVersion rt) i s0 u o) ->
     CausalCut rt spec i b0 s0) ->
  ParentIso rt spec b f ->
  exists final h0,
    Cycles rt b trace final /\
    ParentIso rt spec final last /\
    forall h, h0 <= h ->
      (* Unconditional multi-cycle observational confluence *)
      (uniqueInputTargets d = true ->
       forall s_init trace' s_end,
         TrsInitAt d clocks h i0 f s_init ->
         EventTrace d clocks h ports s_init trace' s_end ->
         map fst trace' = map fst trace ->
         trace' = trace /\
         EventStateFit d s_end /\
         AllDeclaredPresent d s_end /\
         AllCombConsistent d clocks h s_end /\
         FlopsMatch d s_end last) /\
      (* Conditional multi-cycle existence *)
      (ActiveDrainsAfterBlockers d clocks h ->
       PostNbaSettled d clocks h i0 f ->
       (forall s i u o,
          CycleStepIn (inlineVersion rt) f trace s i u o ->
          PostNbaSettled d clocks h i (trsT s u)) ->
       exists s_init s_end,
         TrsInitAt d clocks h i0 f s_init /\
         EventTrace d clocks h ports s_init trace s_end /\
         EventStateFit d s_end /\
         AllDeclaredPresent d s_end /\
         AllCombConsistent d clocks h s_end /\
         FlopsMatch d s_end last).
Proof.
  intros d clocks Cert Hports Hcyc Hsafe Iso0.
  destruct (blackbox_cycles rt spec trace f last Cert Hcyc Hsafe b Iso0)
    as [final [HboxCyc HfinalIso]].
  destruct Iso0 as [_ [HfitF _]].
  destruct (flat_cycles_event_trace_equiv_at rt ports i0 f trace last Hports HfitF Hcyc)
    as [h0 Hev].
  exists final, h0.
  exact (conj HboxCyc (conj HfinalIso Hev)).
Qed.

Definition blackbox_event_trace_equiv_at := blackbox_cycles_event_trace_equiv_at.

Lemma traceChecks_to_flat_cycles rt spec b f rows lastB lastF :
  TraceChecks rt spec b f rows lastB lastF ->
  Cycles (inlineVersion rt) f (map (fun row => (fst (fst row), snd row)) rows) lastF.
Proof.
  intro Htc.
  induction Htc as [b0 f0 | b0 f0 i y o v u rest lastB0 lastF0 _ _ Hflat _ IH];
    cbn [map fst snd].
  - apply cycles_nil.
  - exact (cycles_cons (inlineVersion rt) f0 i o u
      (map (fun row => (fst (fst row), snd row)) rest) lastF0 Hflat IH).
Qed.

Theorem blackbox_trace_event_equiv rt spec ports b f rows lastB lastF :
  let d := concrete_design rt in
  let clocks := concrete_clocks rt in
  let flat_trace := map (fun row => (fst (fst row), snd row)) rows in
  CertifiedCut rt spec ->
  ParentIso rt spec b f ->
  concreteOutputs rt = Done ports ->
  TraceChecks rt spec b f rows lastB lastF ->
  Forall (fun row => snd (fst row) = snd row) rows /\
  ParentIso rt spec lastB lastF /\
  exists h0, forall h, h0 <= h ->
    (* Unconditional multi-cycle observational confluence *)
    (uniqueInputTargets d = true ->
     forall s_init trace' s_end,
       TrsInit d clocks h f s_init ->
       EventTrace d clocks h ports s_init trace' s_end ->
       map fst trace' = map (fun row => fst (fst row)) rows ->
       trace' = flat_trace /\
       EventStateFit d s_end /\
       AllDeclaredPresent d s_end /\
       AllCombConsistent d clocks h s_end /\
       FlopsMatch d s_end lastF) /\
    (* Conditional multi-cycle existence *)
    (ActiveDrainsAfterBlockers d clocks h ->
     PostNbaSettled d clocks h (zeroInputs d clocks) f ->
     (forall s i u o,
        CycleStepIn (inlineVersion rt) f flat_trace s i u o ->
        PostNbaSettled d clocks h i (trsT s u)) ->
     exists s_init s_end,
       TrsInit d clocks h f s_init /\
       EventTrace d clocks h ports s_init flat_trace s_end /\
       EventStateFit d s_end /\
       AllDeclaredPresent d s_end /\
       AllCombConsistent d clocks h s_end /\
       FlopsMatch d s_end lastF).
Proof.
  intros d clocks flat_trace Cert Iso0 Hports Htc.
  destruct (blackbox_trace rt spec b f rows lastB lastF Cert Iso0 Htc) as [Hrows HfinalIso].
  pose proof (traceChecks_to_flat_cycles rt spec b f rows lastB lastF Htc) as Hcyc.
  destruct Iso0 as [_ [HfitF _]].
  destruct (flat_cycles_event_trace_equiv rt ports f flat_trace lastF Hports HfitF Hcyc)
    as [h0 Hev].
  split; [exact Hrows | split; [exact HfinalIso |]].
  exists h0. intros h Hle.
  destruct (Hev h Hle) as [Hconf Hex].
  split; [|exact Hex].
  intros Huniq s_init trace' s_end Hinit Het Hmap.
  apply (Hconf Huniq s_init trace' s_end Hinit Het).
  unfold flat_trace. rewrite map_map. exact Hmap.
Qed.

Theorem blackbox_trace_event_equiv_at rt spec ports i0 b f rows lastB lastF :
  let d := concrete_design rt in
  let clocks := concrete_clocks rt in
  let flat_trace := map (fun row => (fst (fst row), snd row)) rows in
  CertifiedCut rt spec ->
  ParentIso rt spec b f ->
  concreteOutputs rt = Done ports ->
  TraceChecks rt spec b f rows lastB lastF ->
  Forall (fun row => snd (fst row) = snd row) rows /\
  ParentIso rt spec lastB lastF /\
  exists h0, forall h, h0 <= h ->
    (* Unconditional multi-cycle observational confluence *)
    (uniqueInputTargets d = true ->
     forall s_init trace' s_end,
       TrsInitAt d clocks h i0 f s_init ->
       EventTrace d clocks h ports s_init trace' s_end ->
       map fst trace' = map (fun row => fst (fst row)) rows ->
       trace' = flat_trace /\
       EventStateFit d s_end /\
       AllDeclaredPresent d s_end /\
       AllCombConsistent d clocks h s_end /\
       FlopsMatch d s_end lastF) /\
    (* Conditional multi-cycle existence *)
    (ActiveDrainsAfterBlockers d clocks h ->
     PostNbaSettled d clocks h i0 f ->
     (forall s i u o,
        CycleStepIn (inlineVersion rt) f flat_trace s i u o ->
        PostNbaSettled d clocks h i (trsT s u)) ->
     exists s_init s_end,
       TrsInitAt d clocks h i0 f s_init /\
       EventTrace d clocks h ports s_init flat_trace s_end /\
       EventStateFit d s_end /\
       AllDeclaredPresent d s_end /\
       AllCombConsistent d clocks h s_end /\
       FlopsMatch d s_end lastF).
Proof.
  intros d clocks flat_trace Cert Iso0 Hports Htc.
  destruct (blackbox_trace rt spec b f rows lastB lastF Cert Iso0 Htc) as [Hrows HfinalIso].
  pose proof (traceChecks_to_flat_cycles rt spec b f rows lastB lastF Htc) as Hcyc.
  destruct Iso0 as [_ [HfitF _]].
  destruct (flat_cycles_event_trace_equiv_at rt ports i0 f flat_trace lastF Hports HfitF Hcyc)
    as [h0 Hev].
  split; [exact Hrows | split; [exact HfinalIso |]].
  exists h0. intros h Hle.
  destruct (Hev h Hle) as [Hconf Hex].
  split; [|exact Hex].
  intros Huniq s_init trace' s_end Hinit Het Hmap.
  apply (Hconf Huniq s_init trace' s_end Hinit Het).
  unfold flat_trace. rewrite map_map. exact Hmap.
Qed.
