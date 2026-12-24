From Stdlib Require Import List.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Exec.Value.
Require Import Cyclith.Activation.Exec.Eval.
Require Import Cyclith.Activation.Exec.Address.
Require Import Cyclith.Activation.Exec.Deposit.
Require Import Cyclith.Activation.Exec.Output.
Require Import Cyclith.Activation.Exec.Operands.
Require Import Cyclith.Activation.Spec.Operands.
Require Import Cyclith.Activation.Exec.Statement.
Require Import Cyclith.Activation.Spec.Address.
Require Import Cyclith.Activation.Spec.Statement.
Require Import Cyclith.Activation.Spec.Deposit.
Require Import Cyclith.Check.Core.Layout.
Require Import Cyclith.Check.Access.
Require Export Cyclith.Runtime.Core.IndexedExec.
Require Import Cyclith.Runtime.Core.StripOrigin.
Require Import Cyclith.Runtime.Comb.ConcreteComb.
Require Import Cyclith.Runtime.Comb.CombSettling.
Import ListNotations.

(* The executable payload contains neither process IDs requiring repeated
   lookup nor the source annotations of continuous/input expressions.  Static
   process write analysis is performed before entering the round loop. *)
Inductive IndexedDriverBody :=
| IXContinuous (owner : InstanceId) (target : LValue) (value : Expr)
| IXProcess (payload : option (Process * list Span))
| IXInput (parent child : InstanceId) (id : PortId) (binding : PortBinding)
| IXOutput (parent child : InstanceId) (id : PortId) (binding : PortBinding)
| IXExternal (parent child : InstanceId).

Record IndexedDriver := {
  indexed_driver_path : list InstanceId;
  indexed_driver_body : IndexedDriverBody
}.

Definition stripInputBinding b := match b with
  | InputValue x => InputValue (stripExpr x)
  | InputDefault x => InputDefault (stripExpr x)
  | _ => b end.

Definition compileDriver ix driver : IndexedDriver :=
  {| indexed_driver_path := driver_path driver;
     indexed_driver_body := match driver_body driver with
     | ContinuousDriver owner c =>
         IXContinuous owner (stripTarget (continuous_target c))
           (stripExpr (continuous_value c))
     | ProcessDriver id => IXProcess
         (match ixProcess ix id with
          | None => None
          | Some p => Some (stripProcess p,
              normalizedSpans (idx_source ix) (bodyWrites (idx_source ix) false p))
          end)
     | InputDriver parent child id binding =>
         IXInput parent child id (stripInputBinding binding)
     | OutputDriver parent child id binding => IXOutput parent child id binding
     | ExternalDriver parent child => IXExternal parent child end |}.

Definition compileDrivers ix clocks selected :=
  map (compileDriver ix) (enumerateDrivers (idx_source ix) clocks selected).

Definition indexedExpressionRunner ix owner height :=
  statementBody (indexedRunStmt ix owner height).

Definition indexedExtractSpan ix path env span : Result CombEffect :=
  let k := storage span in
  take decl <- require (ixSymbol ix k);
  take l <- require (ixShape ix (symbol_type decl));
  match lookup env (InstanceSlot k) with
  | None => Done []
  | Some v =>
    if N.eqb (low span) 0 && N.eqb (high span) (sizeOf l) then
      Done [scoped path (RootAt l (InstanceSlot k)) v]
    else collect (pieceWrite path l k) (spanPieces span 0 (leaves l [] v)) end.

Definition indexedProcessEffect ix path height p spans node :=
  take result <- indexedActivate ix height p (enter node);
  match result with
  | (FellThrough env, []) =>
      take patches <- collect (indexedExtractSpan ix path env) spans;
      Done (concat patches)
  | _ => Invalid end.

Fixpoint indexedRunOutput ix childValue ctx := match ctx with
  | ChildResult i => indexedAtType ix i (Done childValue)
  | OutputConvert cv inner =>
      indexedCastResult ix cv (indexedRunOutput ix childValue inner) end.

Definition indexedCaptureOutput ix parent run env binding childValue
    : Result (option (Address * Value)) :=
  match binding with
  | OutputValue target ctx =>
      take a <- indexedResolveTarget ix parent run env target;
      take v <- indexedRunOutput ix childValue ctx; Done (Some (a,v))
  | OpenOutput _ => Done None
  | _ => Invalid end.

Definition indexedRunDriver ix height
    (external : nat -> InstanceId -> InstanceId -> list InstanceId -> HMap -> Result CombEffect)
    driver snapshot : Result CombEffect :=
  let path := indexed_driver_path driver in
  take node <- require (descend path snapshot);
  match indexed_driver_body driver with
  | IXContinuous owner target value =>
      take a <- indexedResolveTarget ix owner
        (indexedExpressionRunner ix owner height) (enter node) target;
      take v <- indexedRunExpr ix owner
        (indexedExpressionRunner ix owner height) (enter node) value;
      take ignored <- store (enter node) a v;
      Done [scoped path a v]
  | IXProcess payload =>
      take ps <- require payload;
      indexedProcessEffect ix path height (fst ps) (snd ps) node
  | IXInput parent child id binding =>
      take p <- require (ixPin ix id);
      take l <- require (ixShape ix (port_type p));
      take value <- (match binding with
        | InputValue x => indexedRunExpr ix parent
            (indexedExpressionRunner ix parent height) (enter node) x
        | InputDefault x => take sub <- require (HMap.child node child);
            indexedRunExpr ix child (indexedExpressionRunner ix child height) (enter sub) x
        | _ => Invalid end);
      take v <- checked l value;
      Done [scoped (path ++ [child]) (RootAt l (InstanceSlot (port_internal p))) v]
  | IXOutput parent child id binding =>
      take p <- require (ixPin ix id);
      take sub <- require (HMap.child node child);
      take value <- fetch (lookup (enter sub) (InstanceSlot (port_internal p)));
      take w <- indexedCaptureOutput ix parent
        (indexedExpressionRunner ix parent height) (enter node) binding value;
      match w with
      | Some (a,v) => take ignored <- store (enter node) a v; Done [scoped path a v]
      | None => Done [] end
  | IXExternal parent child => external height parent child path snapshot end.

Definition indexedRound ix drivers external height snapshot :=
  finishConcreteRound snapshot
    (map (fun driver => indexedRunDriver ix height external driver snapshot) drivers).

Lemma indexedExpressionRunner_eq d owner height f env :
  indexedExpressionRunner (indexDesign d) owner height f env =
  expressionRunner d owner height f env.
Proof.
  unfold indexedExpressionRunner, expressionRunner, statementBody.
  now rewrite indexedRunStmt_eq.
Qed.

Lemma indexedExtractSpan_eq d path env span :
  indexedExtractSpan (indexDesign d) path env span = extractSpan d path env span.
Proof.
  unfold indexedExtractSpan, extractSpan. rewrite ixSymbol_eq.
  destruct (table_lookup symbol_id_eq_dec (storage span) (symbol_table d));
    cbn; [rewrite ixShape_eq |]; reflexivity.
Qed.

Lemma indexedProcessEffect_eq d path height p node :
  indexedProcessEffect (indexDesign d) path height (stripProcess p)
    (normalizedSpans d (bodyWrites d false p)) node =
  processEffect d path height p node.
Proof.
  unfold indexedProcessEffect, processEffect.
  rewrite indexedActivate_eq, activate_strip.
  destruct (activate d height p (enter node)) as [[out ws]| | | |];
    cbn; try reflexivity.
  destruct out; destruct ws; cbn [next]; try reflexivity.
  match goal with |- context [indexedExtractSpan _ _ ?e] => rename e into env end.
  assert (E : forall spans,
    collect (indexedExtractSpan (indexDesign d) path env) spans =
    collect (extractSpan d path env) spans).
  { intro spans. induction spans as [|s rest IH]; cbn; [reflexivity|].
    now rewrite indexedExtractSpan_eq, IH. }
  now rewrite E.
Qed.

Lemma indexedRunOutput_eq d childValue ctx :
  indexedRunOutput (indexDesign d) childValue ctx = runOutput d childValue ctx.
Proof.
  induction ctx; cbn [indexedRunOutput runOutput];
    [apply indexedAtType_eq | now rewrite IHctx, indexedCastResult_eq].
Qed.

Lemma indexedDriverExpr_eq d owner height env x :
  indexedRunExpr (indexDesign d) owner
    (indexedExpressionRunner (indexDesign d) owner height) env x =
  runExpr d owner (expressionRunner d owner height) env x.
Proof.
  transitivity (indexedRunExpr (indexDesign d) owner
    (expressionRunner d owner height) env x).
  - apply indexedRunExpr_ext. apply indexedExpressionRunner_eq.
  - apply indexedRunExpr_eq.
Qed.

Lemma indexedDriverTarget_eq d owner height env x :
  indexedResolveTarget (indexDesign d) owner
    (indexedExpressionRunner (indexDesign d) owner height) env x =
  resolveTarget d owner (expressionRunner d owner height) env x.
Proof.
  transitivity (indexedResolveTarget (indexDesign d) owner
    (expressionRunner d owner height) env x).
  - apply indexedResolveTarget_ext. apply indexedExpressionRunner_eq.
  - apply indexedResolveTarget_eq.
Qed.

Lemma indexedCaptureOutput_eq d parent height env binding childValue :
  indexedCaptureOutput (indexDesign d) parent
    (indexedExpressionRunner (indexDesign d) parent height) env binding childValue =
  captureOutput d parent (expressionRunner d parent height) env binding childValue.
Proof.
  destruct binding; cbn [indexedCaptureOutput captureOutput]; try reflexivity.
  now rewrite indexedDriverTarget_eq, indexedRunOutput_eq.
Qed.

Lemma indexedRunDriver_eq d height external driver snapshot :
  indexedRunDriver (indexDesign d) height external
    (compileDriver (indexDesign d) driver) snapshot =
  runDriver d height external driver snapshot.
Proof.
  destruct driver as [path body].
  unfold indexedRunDriver, compileDriver, runDriver; cbn.
  destruct (descend path snapshot) as [node|]; cbn; [|reflexivity].
  destruct body as [owner c | id | parent child id binding |
    parent child id binding | parent child]; cbn.
  - unfold captureContinuous.
    rewrite indexedDriverTarget_eq, indexedDriverExpr_eq,
      resolveTarget_strip, runExpr_strip.
    destruct (resolveTarget d owner (expressionRunner d owner height) (enter node)
      (continuous_target c)); cbn; try reflexivity.
    destruct (runExpr d owner (expressionRunner d owner height) (enter node)
      (continuous_value c)); cbn; try reflexivity.
    destruct (store (enter node) a v); reflexivity.
  - rewrite ixProcess_eq.
    destruct (table_lookup process_id_eq_dec id (process_table d)) as [proc|];
      cbn; [apply indexedProcessEffect_eq | reflexivity].
  - rewrite ixPin_eq.
    destruct (table_lookup port_id_eq_dec id (port_table d)) as [port|]; cbn; [|reflexivity].
    rewrite ixShape_eq.
    destruct (shapeOf d (port_type port)); cbn; [|reflexivity].
    destruct binding; cbn [stripInputBinding]; try reflexivity.
    + now rewrite indexedDriverExpr_eq, runExpr_strip.
    + destruct (HMap.child node child); cbn; [|reflexivity].
      now rewrite indexedDriverExpr_eq, runExpr_strip.
  - rewrite ixPin_eq.
    destruct (table_lookup port_id_eq_dec id (port_table d)) as [port|]; cbn; [|reflexivity].
    destruct (HMap.child node child) as [sub|]; cbn; [|reflexivity].
    apply indexed_next_ext; [reflexivity|intro value]. now rewrite indexedCaptureOutput_eq.
  - reflexivity.
Qed.

Theorem indexedRound_eq d clocks selected external height snapshot :
  indexedRound (indexDesign d) (compileDrivers (indexDesign d) clocks selected)
    external height snapshot =
  concreteRound d clocks selected external height snapshot.
Proof.
  unfold indexedRound, compileDrivers, concreteRound. rewrite map_map.
  f_equal. apply map_ext. intro driver. apply indexedRunDriver_eq.
Qed.
