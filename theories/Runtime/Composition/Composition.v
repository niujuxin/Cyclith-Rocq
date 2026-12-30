From Stdlib Require Import List.
From Cyclith.Runtime Require Export Composition.CompositionDefs.
From Cyclith.Runtime Require Import Composition.FlatHeight.
Import ListNotations.

Theorem certified_cut_update rt spec hb gated hf j bo fo bs fs u n :
  CertifiedCut rt spec -> CutDelivery rt spec hb gated j bo fo bs fs ->
  edgeTree (concrete_design rt) (fun _ => None) n hf j fs = Done u ->
  exists v, externalUpdate (concrete_design rt) (concrete_clocks rt)
    (concrete_imports rt) hb gated j = Some (Done v) /\
    SlotIso rt spec j (trsT bo v) (trsT fo u).
Proof.
  intros [_ Cert] [c [i [C [_ [D [Iso [Inputs [Update Replay]]]]]]]] Edge.
  destruct (certified_replacement _ _ _ _ _ _ _ _ (Cert _ _ C) D Iso Inputs)
    as [v [y [Run [_ Next]]]].
  destruct (Replay n hf u Edge) as [z Flat].
  destruct (IsolatedCycle_deterministic _ _ _ _ _ _ _ _ _ Run Flat) as [-> _].
  eexists. split; [exact Update|exact Next].
Qed.

Theorem blackbox_cycle rt spec i b f u o :
  CertifiedCut rt spec -> ParentIso rt spec b f -> CausalCut rt spec i b f ->
  MaskedDesignCycle (inlineVersion rt) i f u o ->
  exists v, MaskedDesignCycle rt i b v o /\ ParentIso rt spec (trsT b v) (trsT f u).
Proof.
  intros Cert [BF [FF Old]] [nb [hb [gated [Settled [Coherent [Root Sync]]]]]] [nf [hf Run]].
  apply concreteMaskedCycleRun_exact in Run as [inputs [ports [I [P [flat [S [_ [_ [Edge _]]]]]]]]].
  change (maskedSettle (concrete_design rt) (concrete_clocks rt) (fun _ => None)
    nf hf i f = Done flat) in S.
  pose proof (Sync nf hf flat S) as Frame.
  apply edgePhase_inv in Edge as [_ [E O]].
  destruct (edgeTree_cut_replace (concrete_design rt) (cutMask rt)
    (CutDelivery rt spec hb gated) (SlotIso rt spec)
    (externalUpdate (concrete_design rt) (concrete_clocks rt) (concrete_imports rt) hb gated)
    hb hf _ _ _ _ _ _ _
    (external_absent rt hb gated)
    (fun j bo fo bs fs u n _ D F => certified_cut_update rt spec hb gated hf j bo fo bs fs u n Cert D F)
    Frame E) as [v [V Next]].
  assert (Out : extractPartialOutputs ports gated = Done o).
  { inversion Frame as [j0 b0 f0 x0 y0 Cut PC
      |j0 b0 f0 x0 y0 e Cut Old0 Entry Env Sync0 Kids
      |j0 b0 f0 x0 y0 e Cut Old0 Entry OutEq Sync0 Kids]; subst.
    - congruence.
    - unfold extractPartialOutputs in *. now rewrite Env.
    - now rewrite (OutEq ports). }
  assert (Box : concreteMaskedCycleRun rt nb hb i b = Done (v,o)).
  { unfold concreteMaskedCycleRun. change (concreteInputs rt = Done inputs) in I.
    change (concreteOutputs rt = Done ports) in P. rewrite I,P.
    cbn [next]. unfold runMasked. rewrite Settled. cbn [next].
    apply edgePhase_make; [now apply external_absent|exact V|exact Out]. }
  exists v. split; [now exists nb,hb|]. split.
  - eapply trsT_flops_fit; [exact BF|].
    eapply edgeTree_updateFits; [| |exact V].
    + intros j X. unfold externalUpdate in X.
      unfold rtStates, checkedStates, importedChecks.
      destruct (concrete_imports rt j) eqn:C; [|reflexivity].
      unfold importedComb in X. rewrite C in X. discriminate.
    + intros j result update X U. exact (Coherent j result update X U).
  - split.
    + eapply trsT_flops_fit; [exact FF|].
      eapply edgeTree_updateFits; [| |exact E]; intros; [reflexivity|discriminate].
    + exact Next.
Qed.

Lemma MaskedDesignCycle_deterministic rt i s u o v y :
  MaskedDesignCycle rt i s u o -> MaskedDesignCycle rt i s v y -> u = v /\ o = y.
Proof.
  intros [n [h A]] [m [k B]].
  exact (concreteMaskedCycleRun_deterministic rt n h m k i s u o v y A B).
Qed.

Corollary blackbox_outputs_and_state rt spec i b f u o v y :
  CertifiedCut rt spec -> ParentIso rt spec b f -> CausalCut rt spec i b f ->
  MaskedDesignCycle (inlineVersion rt) i f u o -> MaskedDesignCycle rt i b v y ->
  y = o /\ ParentIso rt spec (trsT b v) (trsT f u).
Proof.
  intros C S A F B. destruct (blackbox_cycle _ _ _ _ _ _ _ C S A F) as [w [Run N]].
  destruct (MaskedDesignCycle_deterministic _ _ _ _ _ _ _ B Run) as [-> ->]. auto.
Qed.

Theorem blackbox_cycles rt spec trace f last : CertifiedCut rt spec ->
  Cycles (inlineVersion rt) f trace last ->
  (forall i o b s, In (i,o) trace -> ParentIso rt spec b s ->
    (exists u, MaskedDesignCycle (inlineVersion rt) i s u o) -> CausalCut rt spec i b s) ->
  forall b, ParentIso rt spec b f ->
  exists final, Cycles rt b trace final /\ ParentIso rt spec final last.
Proof.
  intros Cert Runs. induction Runs as [s|s i o u rest last Step Run IH]; intros Safe b S.
  - exists b. split; [constructor|exact S].
  - destruct (blackbox_cycle _ _ _ _ _ _ _ Cert S (Safe i o b s (or_introl eq_refl) S
      (ex_intro _ u Step)) Step) as [v [B Next]].
    destruct (IH (fun i o b s M => Safe i o b s (or_intror M)) _ Next) as [t [T E]].
    exists t. split; [econstructor; eauto|exact E].
Qed.

Theorem blackbox_trace rt spec b f rows lastB lastF :
  CertifiedCut rt spec -> ParentIso rt spec b f -> TraceChecks rt spec b f rows lastB lastF ->
  Forall (fun row => snd (fst row) = snd row) rows /\ ParentIso rt spec lastB lastF.
Proof.
  intros Cert Old T. revert Old. induction T; intro Old; [split; [constructor|assumption]|].
  destruct (blackbox_outputs_and_state _ _ _ _ _ _ _ _ _ Cert Old H H1 H0) as [E Next].
  destruct (IHT Next) as [Tail Final]. split; [constructor; assumption|exact Final].
Qed.
