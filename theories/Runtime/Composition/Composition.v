From Stdlib Require Import List Lia.
From Cyclith Require Import IR.IR.
From Cyclith.Runtime Require Export Composition.CutBoundary Composition.CutEdge
  Composition.CheckExtends.
From Cyclith.Runtime Require Import Composition.TrieGrowth Comb.RoundFrame Comb.NativeRounds.
Import ListNotations.

Definition ParentIso rt spec := CutRel (concrete_design rt) (cutMask rt)
  (SlotIso rt spec) (rootInstance (concrete_design rt)).

(* The two comparison frames are spliced in opposite directions. An inline
   node in [collapsed] comes from the joint tree and one in [expanded]
   comes from the gated tree. No inline equality between the two runs is
   assumed. Paths stop exactly where the edge traversal will stop. *)
Inductive Splice rt h a z f flat gated collapsed expanded :
    list InstanceId -> InstanceId -> HMap -> HMap -> HMap -> HMap -> Prop :=
| splice_cut p j bo fo bs fs c i : cutMask rt j = true ->
    Delivered rt h gated j c p i bo -> bs = bo ->
    descend (p ++ [j]) f = Some fo -> descend (p ++ [j]) flat = Some fs ->
    Splice rt h a z f flat gated collapsed expanded (p ++ [j]) j bo fo bs fs
| splice_open path j bo fo bs fs e : cutMask rt j = false ->
    entry (concrete_design rt) j = Some e ->
    Crossed path a z flat gated collapsed expanded ->
    descend path gated = Some bs -> descend path flat = Some fs ->
    (forall k, In k (selected_children e) -> exists b' f' x y,
      child bo k = Some b' /\ child fo k = Some f' /\
      child bs k = Some x /\ child fs k = Some y /\
      Splice rt h a z f flat gated collapsed expanded (path ++ [k]) k b' f' x y) ->
    Splice rt h a z f flat gated collapsed expanded path j bo fo bs fs.

Lemma retimed_node rt i b f h a z flat gated collapsed expanded p x y :
  Retimed rt i b f h a z flat gated collapsed expanded ->
  Crossed p a z flat gated collapsed expanded ->
  descend p gated = Some x -> descend p flat = Some y -> variables x = variables y.
Proof.
  intros T C X Y.
  assert (Look : forall k, bindingAt gated p k = bindingAt flat p k).
  { intro k. eapply retimed_lookup; eassumption. }
  destruct C as (u & v & l & r & s & t & U & V & _ & _ & _ & _ & A & _).
  destruct T as [G F _ _ _]. eapply chain_node_equal;
    [exact G|exact F|exact U|exact V|exact X|exact Y|exact A|exact Look].
Qed.

Lemma joint_edge_inv d h ports flat u o :
  EdgePhase d (fun _ => None) h ports flat = Done (u,o) ->
  edgeTree d (fun _ => None) (length (instance_table d)) h (rootInstance d) flat = Done u /\
  extractOutputs ports flat = Done o.
Proof.
  unfold EdgePhase. destruct (edgeTree _ _ _ _ _ _), (extractOutputs _ _);
    cbn; try discriminate. now injection 1 as <- <-.
Qed.

Lemma splice_frame rt spec i b f h a z flat gated collapsed expanded p j bo fo bs fs :
  Retimed rt i b f h a z flat gated collapsed expanded ->
  CutRel (concrete_design rt) (cutMask rt) (SlotIso rt spec) j bo fo ->
  Splice rt h a z f flat gated collapsed expanded p j bo fo bs fs ->
  CutFrame (concrete_design rt) (cutMask rt) (CutDelivery rt h gated f flat) j bo fo bs fs.
Proof.
  intro T. revert p j bo fo bs fs. fix IH 7. intros p j bo fo bs fs Old S.
  destruct Old as [j bo fo Cut Iso|j bo fo e Open Same Entry Children];
    inversion S as [q k u v x y c arg K D Eq O F|q k u v x y en K E C X Y Rec]; subst;
    try congruence.
  - constructor; [exact Cut|]. unfold CutDelivery. eauto 8.
  - assert (en=e) by congruence. subst en.
    eapply FrameInline; [exact Open|exact Same| |exact Entry|].
    + eapply retimed_node; eassumption.
    + intros k M. destruct (Rec k M) as [u [v [x [y [U [V [A [B R]]]]]]]].
      destruct (Children k M) as [u' [v' [U' [V' J]]]].
      assert (u'=u) by congruence. assert (v'=v) by congruence. subst u' v'.
      exists u,v,x,y. split; [exact U|]. split; [exact V|]. split; [exact A|].
      split; [exact B|]. exact (IH _ _ _ _ _ _ J R).
Qed.

Definition CausalCut rt spec i b f := exists h a z flat gated collapsed expanded,
  NoInterleave rt i b f h (AdmissibleCall rt spec f flat) a z flat gated collapsed expanded /\
  Splice rt h a z f flat gated collapsed expanded [] (rootInstance (concrete_design rt))
    b f gated flat.

Lemma same_extraction ports a b : variables a = variables b ->
  extractOutputs ports a = extractOutputs ports b.
Proof. destruct a,b. cbn [variables]. intro E. subst. reflexivity. Qed.

Lemma same_bound d a b : variables a = variables b -> outputsBound d a = outputsBound d b.
Proof. destruct a,b. cbn [variables]. intro E. subst. reflexivity. Qed.

Theorem composition_settled rt spec i b f :
  CertifiedCut rt spec -> ParentIso rt spec b f -> CausalCut rt spec i b f ->
  exists h gated flat,
    CombSettled (cycleComb rt i b) gated /\ CombSettled (cycleComb (inlineVersion rt) i f) flat /\
    variables gated = variables flat /\
    CutFrame (concrete_design rt) (cutMask rt) (CutDelivery rt h gated f flat)
      (rootInstance (concrete_design rt)) b f gated flat /\
    CallsAt rt h gated (AdmissibleCall rt spec f flat) /\
    singleRound (cycleComb rt emptyTree emptyTree) h gated = Done (Build_Round gated false).
Proof.
  intros Cert Old [h [a [z [flat [gated [l [r [N Sp]]]]]]]].
  pose proof (cut_retiming _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Cert)
    (certified_responses rt spec f flat h Cert) N) as T.
  pose proof (splice_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T Old Sp) as Frame.
  destruct N as [A Z Joint Path L D R V U]. destruct (gated_final _ _ _ _ _ _ Path) as [Calls _].
  assert (Root : cutMask rt (rootInstance (concrete_design rt)) = false).
  { destruct (cycle_initial_frame _ _ _ _ A) as [_ [Root _]].
    apply (concrete_cut rt _) in Root. unfold cutMask,selectedExternal. now rewrite Root. }
  assert (Eq : variables gated = variables flat) by (inversion Frame; congruence).
  exists h,gated,flat. split; [|split; [exact Joint|]].
  - exists a. split; [exact A|]. split.
    + split; [exact (gated_chain _ _ _ _ _ _ _ _ _ _ _ T)|].
      apply (singleRound_sound _ h). exact (gated_final_round _ _ _ _ _ _ _ _ _ _ _ T).
    + change (outputsBound (concrete_design rt) gated = true).
      rewrite (same_bound _ _ _ Eq). destruct Joint as [w [_ [_ Bound]]]. exact Bound.
  - split; [exact Eq|]. split; [exact Frame|]. split; [exact Calls|].
    exact (gated_final_round _ _ _ _ _ _ _ _ _ _ _ T).
Qed.

(* One-way simulation constructs the boxed transition. In particular neither
   success nor an update of the boxed parent is an assumption. *)
Theorem blackbox_cycle rt spec i b f u o :
  CertifiedCut rt spec -> ParentIso rt spec b f -> CausalCut rt spec i b f ->
  DesignCycle (inlineVersion rt) i f u o ->
  exists v, DesignCycle rt i b v o /\ ParentIso rt spec (trsT b v) (trsT f u).
Proof.
  intros Cert Old Causal [inputs [ports [t [I [P [Comb [Fits [k E]]]]]]]].
  destruct (composition_settled _ _ _ _ _ Cert Old Causal)
    as [h [gated [flat [Box [Joint [Eq [Frame [Calls Fix]]]]]]]].
  assert (t=flat) by (eapply native_combSettled_unique; eassumption). subst t.
  apply (proj1 (concrete_isolated_edge_exact _ _ _ _ _ Fits)) in E. symmetry in E.
  pose proof (concrete_edge_success_upward (inlineVersion rt) k (h+k) ports flat _ ltac:(lia) E) as Run.
  destruct (joint_edge_inv (concrete_design rt) (h+k) ports flat u o Run) as [Edge Out].
  assert (Absent : forall j, cutMask rt j = false -> concreteExternal rt (h+k) gated j = None).
  { intros j. unfold cutMask,selectedExternal,concreteExternal.
    destruct (importedComb _ j); congruence. }
  destruct (edgeTree_cut_replace (concrete_design rt) (cutMask rt) (CutDelivery rt h gated f flat)
    (SlotIso rt spec) _ (h+k) _ _ _ _ _ _ _ Absent
    (fun j bo fo bs fs fu n _ D F => certified_cut_update rt spec f flat h gated j bo fo bs fs n (h+k) fu
      Cert Calls Fix ltac:(lia) D F) Frame Edge) as [v [V Next]].
  exists v. split; [|exact Next].
  exists inputs,ports,gated. split; [exact I|]. split; [exact P|]. split; [exact Box|].
  pose proof (concreteSettled_fits _ _ _ _ Box) as Fit. split; [exact Fit|]. exists (h+k).
  apply (proj2 (concrete_isolated_edge_exact _ _ _ _ _ Fit)).
  destruct Box as [a [A _]]. destruct (cycle_initial_frame _ _ _ _ A) as [_ [Root _]].
  apply (concrete_cut rt _) in Root. unfold EdgePhase.
  rewrite (Absent _ ltac:(unfold cutMask,selectedExternal; now rewrite Root)),V,
    (same_extraction _ _ _ Eq),Out. reflexivity.
Qed.

Corollary blackbox_outputs_and_state rt spec i b f u o v y :
  CertifiedCut rt spec -> ParentIso rt spec b f -> CausalCut rt spec i b f ->
  DesignCycle (inlineVersion rt) i f u o -> DesignCycle rt i b v y ->
  y = o /\ ParentIso rt spec (trsT b v) (trsT f u).
Proof.
  intros C S A F B. destruct (blackbox_cycle _ _ _ _ _ _ _ C S A F) as [w [Run N]].
  destruct (DesignCycle_deterministic _ _ _ _ _ _ _ B Run) as [-> ->]. auto.
Qed.

Inductive Cycles rt : HMap -> list (HMap * HMap) -> HMap -> Prop :=
| cycles_nil s : Cycles rt s [] s
| cycles_cons s i o u rest last : DesignCycle rt i s u o ->
    Cycles rt (trsT s u) rest last -> Cycles rt s ((i,o)::rest) last.

Theorem blackbox_cycles rt spec trace f last : CertifiedCut rt spec ->
  Cycles (inlineVersion rt) f trace last ->
  (forall i o b s, In (i,o) trace -> ParentIso rt spec b s ->
    (exists u, DesignCycle (inlineVersion rt) i s u o) -> CausalCut rt spec i b s) ->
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

(* A finite trace certificate discharges the call obligations only at states
   actually reached by the two executions. Outputs are deliberately separate
   in the premise. No comparison of syntactic patches occurs. *)
Inductive TraceChecks rt spec : HMap -> HMap -> list (HMap * HMap * HMap) ->
    HMap -> HMap -> Prop :=
| trace_nil b f : TraceChecks rt spec b f [] b f
| trace_step b f i y o v u rest lastB lastF :
    CausalCut rt spec i b f -> DesignCycle rt i b v y ->
    DesignCycle (inlineVersion rt) i f u o ->
    TraceChecks rt spec (trsT b v) (trsT f u) rest lastB lastF ->
    TraceChecks rt spec b f ((i,y,o)::rest) lastB lastF.

Theorem blackbox_trace rt spec b f rows lastB lastF :
  CertifiedCut rt spec -> ParentIso rt spec b f -> TraceChecks rt spec b f rows lastB lastF ->
  Forall (fun row => snd (fst row) = snd row) rows /\ ParentIso rt spec lastB lastF.
Proof.
  intros Cert Old T. revert Old. induction T; intro Old; [split; [constructor|assumption]|].
  destruct (blackbox_outputs_and_state _ _ _ _ _ _ _ _ _ Cert Old H H1 H0) as [E Next].
  destruct (IHT Next) as [Tail Final]. split; [constructor; assumption|exact Final].
Qed.
