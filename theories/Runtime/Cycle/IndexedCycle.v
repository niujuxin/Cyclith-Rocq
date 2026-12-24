From Stdlib Require Import List Bool FMapPositive.
From Cyclith.IR Require Import IR.
From Cyclith.Runtime.Core Require Import DesignIndex FastInitial.
From Cyclith.Runtime.Edge Require Import IndexedEdge.
From Cyclith.Runtime.Comb Require Import CombSettling ConcreteComb ExternalComb IndexedComb IndexedExternal.
From Cyclith.Runtime.Cycle Require Import DesignCertificate.
Import ListNotations.

(* Extensionality at the consumer, not an axiom about function equality. *)
Lemma settleLoop_pointwise f g equal bound n :
  (forall t, f t = g t) -> forall t,
    settleLoop f equal bound n t = settleLoop g equal bound n t.
Proof.
  intro E. induction n as [|n IH]; intro t; [reflexivity|].
  cbn [settleLoop]. rewrite E. destruct (g t) as [r| | | |]; cbn [next];
    try reflexivity. destruct (equal (round_state r) t); [reflexivity|apply IH].
Qed.

(* The paths of opaque calls depend on the cut, not on the snapshot. Cache
   their enumeration once for both the import check and edge hook. *)
Definition compileExternal rt height :=
  let d := concrete_design rt in
  let etrs := importedComb (concrete_imports rt) in
  let drivers := enumerateDrivers d (concrete_clocks rt) (selectedExternal etrs) in
  fun settled j => match etrs j with
  | None => None
  | Some _ => Some (
      match find (externalOccurrence j) drivers with
      | Some driver => match driver_body driver with
          | ExternalDriver parent child =>
              take result <- externalCall d (concrete_clocks rt) etrs height
                parent child (driver_path driver) settled;
              Done (fst result)
          | _ => Invalid end
      | None => Invalid end)
  end.

Lemma compileExternal_eq rt height : compileExternal rt height = concreteExternal rt height.
Proof. reflexivity. Qed.

Definition indexedSettle ix rt n height :=
  let d := concrete_design rt in
  let clocks := concrete_clocks rt in
  let etrs := importedComb (concrete_imports rt) in
  let step := compileRound ix clocks etrs height in
  let init := indexedInitial ix clocks (checkedRecognizers (importedChecks (concrete_imports rt))) in
  if uniqueInputTargets d && uniqueActivePortInternals d then
    fun i s => take t <- init i s; settleLoop step snapshotIdentical (outputsBound d) n t
  else fun _ _ => Invalid.

Theorem indexedSettle_eq rt n height i s :
  indexedSettle (indexDesign (concrete_design rt)) rt n height i s =
  concreteSettle rt n height i s.
Proof.
  unfold indexedSettle, concreteSettle, runTypedDesign. cbv zeta.
  rewrite runConcrete_entry_equivalent. destruct (_ && _); [|reflexivity].
  rewrite indexedInitial_eq. unfold concreteInitial, settleConcrete, settleConcreteFrom.
  destruct (initialCycle _ _ _ i s); cbn [next]; [|reflexivity..].
  apply settleLoop_pointwise. intro t. apply compileRound_eq.
Qed.

(* Partial application to the budgets builds a closed step. In particular
   mtrsRun shares both schedules and the checked port descriptors. *)
Definition indexedCycleRun ix rt n height :=
  let inputs := concreteInputs rt in
  let outputs := concreteOutputs rt in
  let settle := indexedSettle ix rt n height in
  let edges := indexedEdgePhase ix height in
  let hook := compileExternal rt height in
  fun i s =>
    take ignored <- inputs;
    take ports <- outputs;
    take settled <- settle i s;
    edges (hook settled) ports settled.

Theorem indexedCycleRun_eq rt n height i s :
  indexedCycleRun (indexDesign (concrete_design rt)) rt n height i s =
  concreteCycleRun rt n height i s.
Proof.
  unfold indexedCycleRun, concreteCycleRun. cbv zeta.
  destruct (concreteInputs rt), (concreteOutputs rt); cbn [next]; try reflexivity.
  rewrite indexedSettle_eq, compileExternal_eq.
  destruct (concreteSettle rt n height i s); cbn [next]; [|reflexivity..].
  apply indexedEdgePhase_eq.
Qed.

Definition SameMTrs (a b : MTrs) :=
  mtrs_inputs a = mtrs_inputs b /\ mtrs_outputs a = mtrs_outputs b /\
  forall i s, mtrs_func a i s = mtrs_func b i s.

Section Packing.
Context {I F : Type} `{SI : StructuredState I} `{SF : StructuredState F}.

Definition indexedMTrs_rep_n ix rt n height : Result MTrs :=
  take inputs <- concreteInputs rt;
  take outputs <- concreteOutputs rt;
  let run := indexedCycleRun ix rt n height in
  Done {| mtrs_inputs := inputs; mtrs_outputs := outputs;
    mtrs_func := fun i s =>
      match @decodeState I SI i, @decodeState F SF s with
      | Some _, Some _ => match run i s with
          | Done result => result | _ => (emptyTree,emptyTree) end
      | _, _ => (emptyTree,emptyTree) end |}.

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

Variable Pre : I -> F -> Prop.
Lemma sameMTrs_certificate rt a b : SameMTrs a b -> MTrsOf Pre rt b -> MTrsOf Pre rt a.
Proof.
  intros [Ins [Outs Fun]] [Honest [InB [OutB [Bad Good]]]].
  constructor; [exact Honest|]. unfold is_module_trs. rewrite Ins, Outs.
  split; [exact InB|]. split; [exact OutB|]. split; intros i s D; rewrite Fun; auto.
Qed.

Theorem indexedMTrs_rep_n_certified rt n h m :
  HonestImports Pre rt -> ConcreteSufficient Pre rt n h ->
  indexedMTrs_rep_n (indexDesign (concrete_design rt)) rt n h = Done m ->
  MTrsOf Pre rt m.
Proof.
  intros Honest Enough Pack. pose proof (indexedMTrs_rep_n_eq rt n h) as E.
  cbv zeta in E. rewrite Pack in E.
  destruct (@concreteMTrs_rep_n I F SI SF rt n h) eqn:R; try discriminate.
  eapply sameMTrs_certificate; [exact E|]. eapply concreteMTrs_rep_n_certified; eauto.
Qed.
End Packing.
