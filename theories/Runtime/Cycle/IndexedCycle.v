From Stdlib Require Import List Bool NArith FMapPositive.
From Cyclith.IR Require Import IR.
From Cyclith.Runtime.Core Require Import DesignIndex FastInitial.
From Cyclith.Runtime.Edge Require Import IndexedEdge.
From Cyclith.Runtime.Comb Require Import Capacity IndexedComb IndexedExternal.
From Cyclith.Runtime.Cycle Require Export DesignCertificate.
Import ListNotations.

Lemma settleLoop_pointwise {Snapshot} (equal : Snapshot -> Snapshot -> bool)
    (bound : Snapshot -> bool) f g n :
  (forall t, f t = g t) -> forall t,
    settleLoop equal bound f n t = settleLoop equal bound g n t.
Proof.
  intro E. induction n as [|n IH]; intro t; [reflexivity|].
  cbn [settleLoop]. rewrite E. destruct (g t) as [r| | | |]; cbn [next];
    try reflexivity.
  destruct (equal (fst r) t); [reflexivity|apply IH].
Qed.

Lemma settleLoop_ext {Snapshot} (equal : Snapshot -> Snapshot -> bool)
    (bound1 bound2 : Snapshot -> bool) f g n :
  (forall t, bound1 t = bound2 t) ->
  (forall t, f t = g t) -> forall t,
    settleLoop equal bound1 f n t = settleLoop equal bound2 g n t.
Proof.
  intros EB EF. induction n as [|n IH]; intro t; [reflexivity|].
  cbn [settleLoop]. rewrite EF. destruct (g t) as [r| | | |]; cbn [next];
    try reflexivity.
  destruct (equal (fst r) t).
  - destruct (snd r); [reflexivity|now rewrite EB].
  - apply IH.
Qed.

Definition compileExternal (ix : DesignIndex) (rt : ConcreteCycleRuntime)
    (height : nat) : PartialHMap -> InstanceId -> option (Result FlopsUpdate) :=
  let d := concrete_design rt in
  let clocks := concrete_clocks rt in
  let boxes := importedComb (concrete_imports rt) in
  let drivers := enumerateDrivers d clocks (selectedExternal boxes) in
  fun settled j =>
    match boxes j with
    | None => None
    | Some _ => Some (
        match find (externalOccurrence j) drivers with
        | None => Invalid
        | Some driver => match driver_body driver with
            | ExternalDriver parent child =>
                take pair <- compileCall ix clocks boxes height parent child
                  (driver_path driver) settled;
                Done (fst pair)
            | _ => Invalid end
        end)
    end.

Theorem compileExternal_eq rt h snap j :
  compileExternal (indexDesign (concrete_design rt)) rt h snap j =
  externalUpdate (concrete_design rt) (concrete_clocks rt)
    (concrete_imports rt) h snap j.
Proof.
  unfold compileExternal, externalUpdate. cbv zeta.
  destruct (importedComb (concrete_imports rt) j); [|reflexivity].
  f_equal.
  destruct (find (externalOccurrence j) _) as [driver|]; [|reflexivity].
  destruct (driver_body driver); try reflexivity.
  now rewrite compileCall_eq.
Qed.

(* R6: Thread knownCount through settleLoop so indexedKnownCountN runs at most
   once per advancing round and zero times on the unchanged final round. *)
Fixpoint settleLoopKnown (equal : PartialHMap -> PartialHMap -> bool)
    (bound : PartialHMap -> bool)
    (stepKnown : N -> PartialHMap -> Result (PartialHMap * N * bool))
    (capacity : N) (n : nat) (knownCur : N) (snap : PartialHMap) : Result PartialHMap :=
  match n with
  | 0 => Exhausted
  | S rest =>
      take result <- stepKnown knownCur snap;
      let '(after, knownAfter, pend) := result in
      if N.leb knownAfter capacity then
        if equal after snap then
          if pend then Missing
          else if bound snap then Done snap else Missing
        else settleLoopKnown equal bound stepKnown capacity rest knownAfter after
      else Invalid
  end.

Lemma settleLoopKnown_eq equal bound stepKnown step capacity n snap :
  (forall t,
    stepKnown (indexedKnownCountN t) t =
    (take r <- step t; Done (fst r, indexedKnownCountN (fst r), snd r))) ->
  settleLoopKnown equal bound stepKnown capacity n (indexedKnownCountN snap) snap =
  settleLoop equal bound
    (fun st =>
      take result <- step st;
      if N.leb (indexedKnownCountN (fst result)) capacity
      then Done result else Invalid)
    n snap.
Proof.
  intro Hstep. revert snap. induction n as [|n IH]; intro snap;
    cbn [settleLoopKnown settleLoop]; [reflexivity|].
  rewrite Hstep. destruct (step snap) as [[after pend]| | | |]; cbn [next fst snd];
    try reflexivity.
  destruct (N.leb (indexedKnownCountN after) capacity); cbn [next fst snd]; [|reflexivity].
  destruct (equal after snap); [reflexivity | apply IH].
Qed.

Definition indexedMaskedSettle (mi : MaskIndex) (rt : ConcreteCycleRuntime)
    (n height : nat) : InputsState -> FlopsState -> Result PartialHMap :=
  let ix := midx_base mi in
  let d := concrete_design rt in
  let clocks := concrete_clocks rt in
  let etrs := importedComb (concrete_imports rt) in
  let stepKnown := compileRoundKnown ix clocks etrs height in
  let init := indexedMaskedInitial mi clocks (cycleChecks (concrete_imports rt)) in
  let designCap := indexedDesignCapacityN ix in
  let outSyms := indexedOutputSpecs ix in
  let outBound := indexedPartialOutputsBound outSyms in
  if uniqueInputTargetsFast d && uniqueActivePortInternalsFast d then
    fun i s =>
      take snap <- init i s;
      let capacity := (initialCapacityN (treeData snap) + designCap)%N in
      let k0 := indexedKnownCountN snap in
      if N.leb k0 capacity then
        settleLoopKnown partialIdentical outBound stepKnown capacity n k0 snap
      else Invalid
  else fun _ _ => Invalid.

Theorem indexedMaskedSettle_eq rt n h i s :
  indexedMaskedSettle (buildMaskIndex (indexDesign (concrete_design rt))) rt n h i s =
  maskedSettle (concrete_design rt) (concrete_clocks rt)
    (concrete_imports rt) n h i s.
Proof.
  unfold indexedMaskedSettle, maskedSettle, runCapacityDesign. cbv zeta.
  change (midx_base (buildMaskIndex (indexDesign (concrete_design rt))))
    with (indexDesign (concrete_design rt)).
  rewrite uniqueInputTargetsFast_eq, uniqueActivePortInternalsFast_eq.
  destruct (uniqueInputTargets (concrete_design rt) &&
            uniqueActivePortInternals (concrete_design rt)); [|reflexivity].
  rewrite indexedMaskedInitial_eq.
  destruct (initialMaskedCycle _ _ _ i s) as [snap| | | |]; cbn [next]; try reflexivity.
  unfold settleCapacityFrom, settlingCapacityN.
  rewrite indexedDesignCapacityN_eq, indexedKnownCountN_eq.
  destruct (N.leb (informationRankN snap) _); [|reflexivity].
  rewrite <- indexedKnownCountN_eq.
  rewrite (settleLoopKnown_eq partialIdentical
    (indexedPartialOutputsBound (indexedOutputSpecs (indexDesign (concrete_design rt))))
    (compileRoundKnown (indexDesign (concrete_design rt)) (concrete_clocks rt)
      (importedComb (concrete_imports rt)) h)
    (round (concrete_design rt) (concrete_clocks rt) (importedComb (concrete_imports rt)) h)
    _ n snap (fun t => compileRoundKnown_eq _ _ _ _ _ _ eq_refl)).
  apply settleLoop_ext.
  - intro t. apply indexedPartialOutputsBound_eq.
  - intro t. unfold capacityRound.
    destruct (round _ _ _ h t) as [res| | | |]; cbn [next]; try reflexivity.
    now rewrite indexedKnownCountN_eq.
Qed.

Definition indexedCycleRun (ix : DesignIndex) (rt : ConcreteCycleRuntime)
    (n height : nat) : InputsState -> FlopsState -> Result (FlopsUpdate * OutputsState) :=
  let mi := buildMaskIndex ix in
  let inputs := concreteInputs rt in
  let outputs := concreteOutputs rt in
  let settle := indexedMaskedSettle mi rt n height in
  let edges := indexedEdgePhase mi height in
  let hook := compileExternal ix rt height in
  fun i s =>
    take ignored <- inputs;
    take ports <- outputs;
    take settled <- settle i s;
    edges (hook settled) ports settled.

Lemma edgeTree_pointwise d ext1 ext2 fuel h owner settled :
  (forall j, ext1 j = ext2 j) ->
  edgeTree d ext1 fuel h owner settled =
  edgeTree d ext2 fuel h owner settled.
Proof.
  intro E. revert owner settled.
  induction fuel as [|n IH]; intros owner settled; cbn [edgeTree];
    rewrite E; destruct (ext2 owner); try reflexivity.
  destruct (entry d owner) as [occ|]; [|reflexivity].
  f_equal. f_equal. f_equal. apply map_ext. intro j.
  destruct (partialChild settled j); cbn [next]; try reflexivity.
  now rewrite IH.
Qed.

Lemma EdgePhase_pointwise d ext1 ext2 h ports settled :
  (forall j, ext1 j = ext2 j) ->
  EdgePhase d ext1 h ports settled =
  EdgePhase d ext2 h ports settled.
Proof.
  intro E. unfold EdgePhase. rewrite E.
  destruct (ext2 (rootInstance d)); [reflexivity|].
  now rewrite (edgeTree_pointwise d ext1 ext2 _ _ _ _ E).
Qed.

Record CompiledCycle := {
  cc_mask_index : MaskIndex;
  cc_inputs : Result (list PortDescriptor);
  cc_outputs : Result (list PortDescriptor);
  cc_ports_unique : bool;
  cc_design_cap : N;
  cc_out_specs : list (SymbolId * option Layout);
  cc_out_bound : PartialHMap -> bool;
  cc_ext_drivers : list LocatedDriver;
  cc_round : PartialHMap -> Result (PartialHMap * bool);
  cc_init : InputsState -> FlopsState -> Result PartialHMap;
  cc_edges : EdgeHook -> list PortDescriptor -> PartialHMap -> Result (FlopsUpdate * OutputsState);
  cc_external : PartialHMap -> InstanceId -> option (Result FlopsUpdate);
  cc_rounds : nat;
  cc_round_known : N -> PartialHMap -> Result (PartialHMap * N * bool)
}.

Definition compileCycleWith (ix : DesignIndex) (rt : ConcreteCycleRuntime)
    (n height : nat) (inputs outputs : Result (list PortDescriptor))
    : CompiledCycle :=
  let mi := buildMaskIndex ix in
  let d := concrete_design rt in
  let clocks := concrete_clocks rt in
  let etrs := importedComb (concrete_imports rt) in
  let outSpecs := indexedOutputSpecs ix in
  let extDrivers := enumerateDrivers d clocks (selectedExternal etrs) in
  let hook : PartialHMap -> InstanceId -> option (Result FlopsUpdate) :=
    fun settled j =>
      match etrs j with
      | None => None
      | Some _ => Some (
          match find (externalOccurrence j) extDrivers with
          | None => Invalid
          | Some driver => match driver_body driver with
              | ExternalDriver parent child =>
                  take pair <- compileCall ix clocks etrs height parent child
                    (driver_path driver) settled;
                  Done (fst pair)
              | _ => Invalid end
          end)
      end in
  {| cc_mask_index := mi;
     cc_inputs := inputs;
     cc_outputs := outputs;
     cc_ports_unique := uniqueInputTargetsFast d && uniqueActivePortInternalsFast d;
     cc_design_cap := indexedDesignCapacityN ix;
     cc_out_specs := outSpecs;
     cc_out_bound := indexedPartialOutputsBound outSpecs;
     cc_ext_drivers := extDrivers;
     cc_round := compileRound ix clocks etrs height;
     cc_init := indexedMaskedInitial mi clocks (cycleChecks (concrete_imports rt));
     cc_edges := indexedEdgePhase mi height;
     cc_external := hook;
     cc_rounds := n;
     cc_round_known := compileRoundKnown ix clocks etrs height |}.

Definition compileCycle (ix : DesignIndex) (rt : ConcreteCycleRuntime)
    (n height : nat) : CompiledCycle :=
  compileCycleWith ix rt n height (concreteInputs rt) (concreteOutputs rt).

Definition compileCycleChecked (ix : DesignIndex) (rt : ConcreteCycleRuntime)
    (n height : nat) (inputs outputs : list PortDescriptor) : CompiledCycle :=
  compileCycleWith ix rt n height (Done inputs) (Done outputs).

Lemma compileCycleChecked_eq ix rt n height inputs outputs :
  concreteInputs rt = Done inputs ->
  concreteOutputs rt = Done outputs ->
  compileCycleChecked ix rt n height inputs outputs =
  compileCycle ix rt n height.
Proof.
  intros HI HO. unfold compileCycleChecked, compileCycle.
  now rewrite HI, HO.
Qed.

Definition runCompiledCycle (c : CompiledCycle)
    : InputsState -> FlopsState -> Result (FlopsUpdate * OutputsState) :=
  let 'Build_CompiledCycle _ inputs outputs unique cap0 _ outBound _ _ init edges hook rounds stepKnown := c in
  fun i s =>
    take ignored <- inputs;
    take ports <- outputs;
    if unique then
      take snap <- init i s;
      let capacity := (initialCapacityN (treeData snap) + cap0)%N in
      let k0 := indexedKnownCountN snap in
      if N.leb k0 capacity then
        take settled <- settleLoopKnown partialIdentical outBound stepKnown capacity rounds k0 snap;
        edges (hook settled) ports settled
      else Invalid
    else Invalid.

Theorem runCompiledCycle_eq : forall ix rt n height i s,
  runCompiledCycle (compileCycle ix rt n height) i s =
  indexedCycleRun ix rt n height i s.
Proof.
  intros ix rt n height i s.
  unfold runCompiledCycle, compileCycle, compileCycleWith,
    indexedCycleRun, indexedMaskedSettle, compileExternal.
  cbv zeta.
  destruct (concreteInputs rt), (concreteOutputs rt); cbn [next]; try reflexivity.
  destruct (uniqueInputTargetsFast (concrete_design rt) &&
            uniqueActivePortInternalsFast (concrete_design rt)); [|reflexivity].
  destruct (indexedMaskedInitial _ _ _ i s) as [snap| | | |]; cbn [next]; try reflexivity.
  destruct (N.leb (indexedKnownCountN snap) _); [|reflexivity].
  destruct (settleLoopKnown _ _ _ _ n _ snap); cbn [next]; reflexivity.
Qed.

Theorem indexedCycleRun_eq rt n h i s :
  indexedCycleRun (indexDesign (concrete_design rt)) rt n h i s =
  concreteCycleRun rt n h i s.
Proof.
  unfold indexedCycleRun, concreteCycleRun, runCycle, runMasked. cbv zeta.
  change (concreteInputs rt) with (describePorts (concrete_design rt)
    (dataInputs (concrete_design rt) (concrete_clocks rt) (rootInstance (concrete_design rt)))).
  change (concreteOutputs rt) with (describePorts (concrete_design rt)
    (dataOutputs (concrete_design rt) (rootInstance (concrete_design rt)))).
  destruct (describePorts _ _), (describePorts _ _); cbn [next]; try reflexivity.
  rewrite indexedMaskedSettle_eq.
  destruct (maskedSettle _ _ _ n h i s) as [snap| | | |]; cbn [next]; try reflexivity.
  rewrite indexedEdgePhase_eq.
  apply EdgePhase_pointwise.
  intro j. apply compileExternal_eq.
Qed.

Section Packing.
Context {I F : Type} `{SI : StructuredState I} `{SF : StructuredState F}.

Definition indexedMTrs_rep_n (ix : DesignIndex) (rt : ConcreteCycleRuntime)
    (n height : nat) : Result MTrs :=
  take inputs <- concreteInputs rt;
  take outputs <- concreteOutputs rt;
  let run := indexedCycleRun ix rt n height in
  Done {| mtrs_inputs := inputs; mtrs_outputs := outputs;
    mtrs_func := fun i s =>
      match @decodeState I SI i, @decodeState F SF s with
      | Some _, Some _ => match run i s with
          | Done result => result | _ => (emptyTree, emptyTree) end
      | _, _ => (emptyTree, emptyTree) end |}.

Definition checkedCompiledMTrs (c : CompiledCycle)
    (inputs outputs : list PortDescriptor) : MTrs :=
  let run := runCompiledCycle c in
  {| mtrs_inputs := inputs; mtrs_outputs := outputs;
    mtrs_func := fun i s =>
      match @decodeState I SI i, @decodeState F SF s with
      | Some _, Some _ => match run i s with
          | Done result => result | _ => (emptyTree, emptyTree) end
      | _, _ => (emptyTree, emptyTree) end |}.

Theorem indexedMTrs_rep_n_eq rt n h :
  let indexed := indexedMTrs_rep_n (indexDesign (concrete_design rt)) rt n h in
  let reference := @concreteMTrs_rep_n I F SI SF rt n h in
  match indexed, reference with
  | Done a, Done b => SameMTrs a b
  | _, _ => indexed = reference
  end.
Proof.
  unfold indexedMTrs_rep_n, concreteMTrs_rep_n. cbv zeta.
  destruct (concreteInputs rt), (concreteOutputs rt); cbn [next]; try reflexivity.
  split; [reflexivity|]. split; [reflexivity|]. intros i s. cbn [mtrs_func].
  now rewrite indexedCycleRun_eq.
Qed.

Lemma checkedCompiledMTrs_same ix rt n height inputs outputs :
  concreteInputs rt = Done inputs ->
  concreteOutputs rt = Done outputs ->
  match indexedMTrs_rep_n ix rt n height with
  | Done m => SameMTrs (checkedCompiledMTrs (compileCycleChecked ix rt n height inputs outputs)
                          inputs outputs) m
  | _ => False
  end.
Proof.
  intros HI HO. unfold indexedMTrs_rep_n. rewrite HI, HO. cbn [next].
  split; [reflexivity|]. split; [reflexivity|]. intros i s.
  cbn [mtrs_func checkedCompiledMTrs].
  rewrite (compileCycleChecked_eq ix rt n height inputs outputs HI HO).
  now rewrite runCompiledCycle_eq.
Qed.

Context (Pre : I -> F -> Prop).

Lemma sameMTrs_certificate rt h a b :
  SameMTrs a b -> CycleMTrsOf Pre rt h b -> CycleMTrsOf Pre rt h a.
Proof.
  intros [Ins [Outs Fun]] [Honest [InB [OutB [Bad Good]]]].
  constructor; [exact Honest|]. unfold is_module_trs. rewrite Ins, Outs.
  split; [exact InB|]. split; [exact OutB|]. split; intros i s D; rewrite Fun; auto.
Qed.

Theorem indexedMTrs_rep_n_certified rt n h m :
  HonestImports Pre rt h -> ConcreteSufficient Pre rt n h ->
  indexedMTrs_rep_n (indexDesign (concrete_design rt)) rt n h = Done m ->
  CycleMTrsOf Pre rt h m.
Proof.
  intros Honest Enough Pack. pose proof (indexedMTrs_rep_n_eq rt n h) as E.
  cbv zeta in E. rewrite Pack in E.
  destruct (@concreteMTrs_rep_n I F SI SF rt n h) eqn:R; try discriminate.
  eapply sameMTrs_certificate; [exact E|].
  eapply concreteMTrs_rep_n_certified; eauto.
Qed.

Theorem checkedCompiledMTrs_certified rt n h inputs outputs :
  HonestImports Pre rt h -> ConcreteSufficient Pre rt n h ->
  concreteInputs rt = Done inputs ->
  concreteOutputs rt = Done outputs ->
  CycleMTrsOf Pre rt h
    (checkedCompiledMTrs
      (compileCycleChecked (indexDesign (concrete_design rt)) rt n h inputs outputs)
      inputs outputs).
Proof.
  intros Honest Enough HI HO.
  pose proof (checkedCompiledMTrs_same (indexDesign (concrete_design rt)) rt n h
    inputs outputs HI HO) as S.
  destruct (indexedMTrs_rep_n (indexDesign (concrete_design rt)) rt n h) eqn:R;
    try contradiction.
  eapply sameMTrs_certificate; [exact S|].
  eapply indexedMTrs_rep_n_certified; eauto.
Qed.
End Packing.
