From Stdlib Require Import List.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Exec.Value.
Require Import Cyclith.Activation.Exec.Operands.
Require Import Cyclith.Activation.Exec.Eval.
Require Import Cyclith.Activation.Exec.Output.
Require Import Cyclith.Activation.Exec.Deposit.
Require Import Cyclith.Activation.Spec.Address.
Require Import Cyclith.Runtime.Comb.ConcreteComb.
Require Import Cyclith.Runtime.Comb.ExternalComb.
Require Export Cyclith.Runtime.Comb.IndexedComb.
Import ListNotations.

Definition indexedExternalInput ix parent child height parentNode e supplied row :=
  let p := snd row in
  take q <- require (namedPort supplied (port_name p));
  take binding <- require (bindingFor e (fst row));
  take v <- match binding with
    | InputValue x => indexedRunExpr ix parent
        (indexedExpressionRunner ix parent height) (enter parentNode) x
    | InputDefault x => indexedRunExpr ix child
        (indexedExpressionRunner ix child height) emptyEnv x
    | _ => Invalid end;
  take value <- checked (comb_port_layout q) v;
  Done (comb_port_symbol q,value).

Definition indexedExternalOutput ix parent height path parentNode e supplied outputs row :=
  let p := snd row in
  take q <- require (namedPort supplied (port_name p));
  take v <- fetch (lookup (enter outputs) (InstanceSlot (comb_port_symbol q)));
  take value <- checked (comb_port_layout q) v;
  take binding <- require (bindingFor e (fst row));
  take w <- indexedCaptureOutput ix parent
    (indexedExpressionRunner ix parent height) (enter parentNode) binding value;
  match w with
  | None => Done []
  | Some (a,v) => take ignored <- store (enter parentNode) a v;
      Done [scoped path a v] end.

(* All design-only work is outside the snapshot closure.  In particular,
   interface validation, port filtering, and instance lookup are shared by
   every invocation of the compiled opaque-child call. *)
Definition compileCall ix clocks (etrs : CombExternals) height parent child path
    : HMap -> Result (HMap * CombEffect) :=
  match etrs child with
  | None => fun _ => Invalid
  | Some blackbox =>
    let inputs := dataInputs (idx_source ix) clocks child in
    let outputs := dataOutputs (idx_source ix) child in
    let interface := externalInterface (idx_source ix) clocks child blackbox in
    let instance := ixInstance ix child in
    if interface then fun snapshot =>
      take parentNode <- require (descend path snapshot);
      take opaque <- require (HMap.child parentNode child);
      take e <- require instance;
      take values <- finishIndependent (map
        (indexedExternalInput ix parent child height parentNode e (comb_inputs blackbox))
        inputs);
      let result := comb_step blackbox (packInputs values) opaque in
      take writes <- finishIndependent (map
        (indexedExternalOutput ix parent height path parentNode e
          (comb_outputs blackbox) (snd result)) outputs);
      Done (fst result,concat writes)
    else fun _ => Invalid
  end.

Definition compileExternalDriver ix clocks etrs height parent child path
    : HMap -> Result CombEffect :=
  let call := compileCall ix clocks etrs height parent child path in
  fun snapshot => take result <- call snapshot; Done (snd result).

Lemma indexedExternalInput_eq d parent child height parentNode e supplied row :
  indexedExternalInput (indexDesign d) parent child height parentNode e supplied row =
  externalInput d parent child height parentNode e supplied row.
Proof.
  unfold indexedExternalInput, externalInput.
  destruct (require (namedPort supplied (port_name (snd row)))) as [q| | | |];
    cbn; try reflexivity.
  destruct (require (bindingFor e (fst row))) as [binding| | | |];
    cbn; try reflexivity.
  destruct binding; cbn; try reflexivity; now rewrite indexedDriverExpr_eq.
Qed.

Lemma indexedExternalOutput_eq d parent height path parentNode e supplied outputs row :
  indexedExternalOutput (indexDesign d) parent height path parentNode e supplied outputs row =
  externalOutput d parent height path parentNode e supplied outputs row.
Proof.
  unfold indexedExternalOutput, externalOutput.
  repeat (apply indexed_next_ext; [reflexivity|intro]).
  now rewrite indexedCaptureOutput_eq.
Qed.

Theorem compileCall_eq d clocks etrs height parent child path snapshot :
  compileCall (indexDesign d) clocks etrs height parent child path snapshot =
  externalCall d clocks etrs height parent child path snapshot.
Proof.
  unfold compileCall, externalCall.
  destruct (etrs child) as [blackbox|]; cbn; [|reflexivity].
  destruct (externalInterface d clocks child blackbox); [|reflexivity].
  rewrite ixInstance_eq. change (table_lookup instance_id_eq_dec child
    (instance_table d)) with (entry d child).
  destruct (require (descend path snapshot)) as [h| | | |]; cbn; try reflexivity.
  destruct (require (HMap.child h child)) as [opaque| | | |]; cbn; try reflexivity.
  destruct (require (entry d child)) as [i| | | |]; cbn; try reflexivity.
  assert (I : map (indexedExternalInput (indexDesign d) parent child height h i
      (comb_inputs blackbox)) (dataInputs d clocks child) =
    map (externalInput d parent child height h i (comb_inputs blackbox))
      (dataInputs d clocks child)).
  { apply map_ext. intro row. apply indexedExternalInput_eq. }
  rewrite I.
  destruct (finishIndependent (map
    (externalInput d parent child height h i (comb_inputs blackbox))
    (dataInputs d clocks child))); cbn; try reflexivity.
  assert (O : forall outputs,
    map (indexedExternalOutput (indexDesign d) parent height path h i
      (comb_outputs blackbox) outputs) (dataOutputs d child) =
    map (externalOutput d parent height path h i (comb_outputs blackbox) outputs)
      (dataOutputs d child)).
  { intro outputs. apply map_ext. intro row. apply indexedExternalOutput_eq. }
  now rewrite O.
Qed.

Theorem compileExternalDriver_eq d clocks etrs height parent child path snapshot :
  compileExternalDriver (indexDesign d) clocks etrs height parent child path snapshot =
  externalDriver d clocks etrs height parent child path snapshot.
Proof.
  unfold compileExternalDriver, externalDriver. now rewrite compileCall_eq.
Qed.

(* Specialize each opaque call before the Jacobi loop. A driver closure
   receives only the current snapshot; no lookup of the cut is repeated. *)
Definition compileRoundDriver ix clocks etrs height driver : HMap -> Result CombEffect :=
  match indexed_driver_body driver with
  | IXExternal parent child =>
      let call := compileExternalDriver ix clocks etrs height parent child (indexed_driver_path driver) in
      fun t => take ignored <- require (descend (indexed_driver_path driver) t); call t
  | _ => indexedRunDriver ix height (externalDriver (idx_source ix) clocks etrs) driver
  end.

Lemma compileRoundDriver_eq d clocks etrs h dr t :
  compileRoundDriver (indexDesign d) clocks etrs h dr t =
  indexedRunDriver (indexDesign d) h (externalDriver d clocks etrs) dr t.
Proof.
  destruct dr as [path body]. destruct body; try reflexivity.
  cbn [compileRoundDriver indexed_driver_body indexed_driver_path].
  unfold indexedRunDriver. cbn [indexed_driver_body indexed_driver_path].
  apply indexed_next_ext; [reflexivity|intro]. apply compileExternalDriver_eq.
Qed.

Definition compileRound ix clocks etrs height :=
  let drivers := compileDrivers ix clocks (selectedExternal etrs) in
  let steps := map (compileRoundDriver ix clocks etrs height) drivers in
  fun snapshot => finishConcreteRound snapshot (map (fun step => step snapshot) steps).

Lemma compileRound_eq d clocks etrs height snapshot :
  compileRound (indexDesign d) clocks etrs height snapshot =
  concreteRound d clocks (selectedExternal etrs) (externalDriver d clocks etrs) height snapshot.
Proof.
  rewrite <- indexedRound_eq. unfold compileRound, indexedRound. rewrite map_map.
  f_equal. apply map_ext. intro driver. apply compileRoundDriver_eq.
Qed.
