From Stdlib Require Import List Bool FMapPositive.
From Cyclith Require Import IR.IR Check.Access
  Activation.Exec.Operands Activation.Exec.Operators Activation.Exec.Conversion
  Activation.Exec.Region Activation.Exec.Prepare Activation.Exec.Invoke
  Activation.Spec.Operators Activation.Spec.Control
  Activation.Proofs.RegionLaws
  Activation.Masked.Storage Activation.Masked.Eval Activation.Masked.Address
  Activation.Masked.Assignment Activation.Masked.Control Activation.Masked.Statement
  Activation.Masked.HeightLaws.
Import ListNotations.

(* Root-only independence: all owners in the evaluator equations are explicit.
   In particular these equations never replace an owner by the ambient root. *)
Lemma fp_next {A B} (r : Result A) (f g : A -> Result B) :
  (forall a, f a = g a) -> next r f = next r g.
Proof. intro E. destruct r; cbn; auto. Qed.

Lemma fp_next_congr {A B} (r s : Result A) (f g : A -> Result B) :
  r = s -> (forall a, f a = g a) -> next r f = next s g.
Proof. intros -> E. now apply fp_next. Qed.

Lemma fp_layoutOf d j fuel ty :
  layoutOf (footprintDesign d j) fuel ty = layoutOf d fuel ty.
Proof.
  revert ty. induction fuel as [|fuel IH]; intro ty; cbn [layoutOf]; [reflexivity|].
  change (type_table (footprintDesign d j)) with (type_table d).
  destruct (table_lookup type_id_eq_dec ty (type_table d)) as [t|]; [|reflexivity].
  destruct (type_desc t); cbn; try rewrite IH; try reflexivity.
Qed.

Lemma fp_shapeOf d j ty : shapeOf (footprintDesign d j) ty = shapeOf d ty.
Proof. apply fp_layoutOf. Qed.

Lemma fp_packedAtb d j ty : packedAtb (footprintDesign d j) ty = packedAtb d ty.
Proof. unfold packedAtb. now rewrite fp_layoutOf. Qed.

Lemma fp_underlying d j fuel ty :
  underlying (footprintDesign d j) fuel ty = underlying d fuel ty.
Proof.
  revert ty. induction fuel; intro ty; cbn [underlying]; [reflexivity|].
  change (type_table (footprintDesign d j)) with (type_table d).
  destruct (table_lookup type_id_eq_dec ty (type_table d)); [|reflexivity].
  destruct (type_desc t); auto.
Qed.

Lemma fp_dimension d j fuel ty : dimension (footprintDesign d j) fuel ty = dimension d fuel ty.
Proof.
  revert ty. induction fuel; intro ty; cbn [dimension]; [reflexivity|].
  unfold resolve. rewrite fp_underlying.
  change (length (type_table (footprintDesign d j))) with (length (type_table d)).
  destruct (underlying d (length (type_table d)) ty) as [[k t]|]; [|reflexivity].
  destruct t; try reflexivity; try apply IHfuel.
Qed.

Lemma fp_selectValue d j ty v w :
  selectValue (footprintDesign d j) ty v w = selectValue d ty v w.
Proof.
  destruct v; cbn [selectValue]; [now rewrite fp_dimension|now rewrite fp_shapeOf].
Qed.

Lemma fp_asIndex d j ty v : asIndex (footprintDesign d j) ty v = asIndex d ty v.
Proof. unfold asIndex. now rewrite fp_packedAtb. Qed.

Lemma fp_conversion d j cv v : runConversion (footprintDesign d j) cv v = runConversion d cv v.
Proof. unfold runConversion. now rewrite !fp_packedAtb. Qed.

Lemma fp_memberValue d j fi v : memberValue (footprintDesign d j) fi v = memberValue d fi v.
Proof.
  unfold memberValue. change (field_table (footprintDesign d j)) with (field_table d).
  destruct (table_lookup field_id_eq_dec fi (field_table d)); cbn; [|reflexivity].
  now rewrite fp_packedAtb.
Qed.

Lemma fp_locate d j ty l w :
  locate (footprintDesign d j) ty l w = locate d ty l w.
Proof. unfold locate. destruct l; rewrite ?fp_dimension; reflexivity. Qed.

Lemma fp_locateField d j fi :
  locateField (footprintDesign d j) fi = locateField d fi.
Proof.
  unfold locateField. change (field_table (footprintDesign d j)) with (field_table d).
  destruct (table_lookup field_id_eq_dec fi (field_table d)); cbn; [|reflexivity].
  now rewrite fp_packedAtb.
Qed.

Lemma fp_allocateSlot d j env k :
  allocateSlot (footprintDesign d j) env k = allocateSlot d env k.
Proof.
  unfold allocateSlot. change (symbol_table (footprintDesign d j)) with (symbol_table d).
  destruct (lookup (partialData env) k); [reflexivity|].
  destruct (table_lookup _ _ _); cbn [require next]; [|reflexivity].
  rewrite fp_shapeOf. reflexivity.
Qed.

Lemma fp_depositOne d j env w :
  depositOne (footprintDesign d j) env w = depositOne d env w.
Proof. unfold depositOne. now rewrite fp_allocateSlot. Qed.

Lemma fp_deposit d j env ws :
  deposit (footprintDesign d j) env ws = deposit d env ws.
Proof.
  revert env. induction ws; intro env; cbn [deposit]; [reflexivity|].
  rewrite fp_depositOne. apply fp_next; auto.
Qed.

Lemma fp_store d j env a v :
  store (footprintDesign d j) env a v = store d env a v.
Proof.
  unfold store. destruct a; [reflexivity| |];
    (apply fp_next; intro ws; apply fp_deposit).
Qed.

Lemma fp_expr_all d j owner body env :
  (forall x, evalPartial (footprintDesign d j) owner body env x = evalPartial d owner body env x) /\
  (forall xs, runArgs (footprintDesign d j) owner body env xs = runArgs d owner body env xs) /\
  (forall s, runWindow (footprintDesign d j) owner body env s = runWindow d owner body env s).
Proof.
  apply (Expr_all_ind
    (fun x => evalPartial (footprintDesign d j) owner body env x = evalPartial d owner body env x)
    (fun xs => runArgs (footprintDesign d j) owner body env xs = runArgs d owner body env xs)
    (fun s => runWindow (footprintDesign d j) owner body env s = runWindow d owner body env s));
    intros; cbn [evalPartial runArgs runWindow];
    fold (evalPartial (footprintDesign d j) owner body env) (evalPartial d owner body env)
      (runArgs (footprintDesign d j) owner body env) (runArgs d owner body env)
      (runWindow (footprintDesign d j) owner body env) (runWindow d owner body env);
    rewrite ?fp_shapeOf, ?fp_packedAtb, ?fp_conversion,
      ?fp_selectValue, ?fp_memberValue, ?fp_asIndex, ?fp_locate, ?fp_locateField,
      ?H, ?H0, ?H1;
    try reflexivity.
  all: repeat first [reflexivity | progress rewrite ?fp_shapeOf, ?fp_packedAtb, ?fp_conversion,
      ?fp_selectValue, ?fp_memberValue, ?fp_asIndex, ?fp_locate, ?fp_locateField |
    apply fp_next_congr | intro].
Qed.

Lemma fp_evalPartial d j owner body env x :
  evalPartial (footprintDesign d j) owner body env x = evalPartial d owner body env x.
Proof. apply (proj1 (fp_expr_all d j owner body env)). Qed.

Lemma fp_evalDemand d j owner body env x :
  evalDemand (footprintDesign d j) owner body env x = evalDemand d owner body env x.
Proof. unfold evalDemand. now rewrite fp_evalPartial. Qed.

Lemma fp_runWindow d j owner body env x :
  runWindow (footprintDesign d j) owner body env x = runWindow d owner body env x.
Proof. apply (proj2 (proj2 (fp_expr_all d j owner body env))). Qed.

Lemma fp_resolvePartialTarget d j owner body env x :
  resolvePartialTarget (footprintDesign d j) owner body env x =
  resolvePartialTarget d owner body env x.
Proof.
  assert (All :
    (forall x, resolvePartialTarget (footprintDesign d j) owner body env x =
      resolvePartialTarget d owner body env x) /\
    (forall xs, resolvePartialTargets (footprintDesign d j) owner body env xs =
      resolvePartialTargets d owner body env xs)).
  { apply (LValue_all_ind
      (fun x => resolvePartialTarget (footprintDesign d j) owner body env x =
        resolvePartialTarget d owner body env x)
      (fun xs => resolvePartialTargets (footprintDesign d j) owner body env xs =
        resolvePartialTargets d owner body env xs));
      intros; cbn [resolvePartialTarget resolvePartialTargets];
      fold (resolvePartialTarget (footprintDesign d j) owner body env)
        (resolvePartialTarget d owner body env)
        (resolvePartialTargets (footprintDesign d j) owner body env)
        (resolvePartialTargets d owner body env);
      rewrite ?fp_shapeOf, ?H, ?H0, ?fp_runWindow;
      repeat first [reflexivity | progress rewrite ?fp_locate, ?fp_locateField | apply fp_next_congr | intro]. }
  apply All.
Qed.

Lemma fp_runCaptured d j old x :
  runCaptured (footprintDesign d j) old x = runCaptured d old x.
Proof.
  induction x; cbn [runCaptured]; [reflexivity|].
  unfold castResult,atType. rewrite IHx, fp_shapeOf.
  repeat first [reflexivity | progress rewrite ?fp_conversion | apply fp_next_congr | intro].
Qed.

Lemma fp_runCompound d j owner body env old ctx :
  runCompound (footprintDesign d j) owner body env old ctx =
  runCompound d owner body env old ctx.
Proof.
  induction ctx; cbn [runCompound]; unfold castResult,atType;
    rewrite ?IHctx, ?fp_shapeOf, ?fp_runCaptured, ?fp_packedAtb,
      ?fp_evalDemand;
    repeat first [reflexivity | progress rewrite ?fp_conversion | apply fp_next_congr | intro].
Qed.

Lemma fp_capturePartialWrite d j owner body env stmt :
  capturePartialWrite (footprintDesign d j) owner body env stmt =
  capturePartialWrite d owner body env stmt.
Proof.
  destruct stmt; cbn [capturePartialWrite]; try reflexivity;
    rewrite fp_resolvePartialTarget; apply fp_next; intro addr; try reflexivity.
  unfold runRhs. match goal with a : Assignment |- _ => destruct (assignment_rhs a) end;
    rewrite ?fp_evalDemand, ?fp_runCompound; reflexivity.
Qed.

Lemma fp_runLabel d j owner body env mode a label :
  runLabel (footprintDesign d j) owner body env mode a label =
  runLabel d owner body env mode a label.
Proof. destruct mode,label; cbn [runLabel]; rewrite ?fp_evalDemand; reflexivity. Qed.

Lemma fp_runItem d j owner body env mode a labels :
  runItem (footprintDesign d j) owner body env mode a labels =
  runItem d owner body env mode a labels.
Proof.
  induction labels; cbn [runItem]; [reflexivity|]. rewrite fp_runLabel, IHlabels. reflexivity.
Qed.

Lemma fp_runTest d j owner body env selector t :
  runTest (footprintDesign d j) owner body env selector t =
  runTest d owner body env selector t.
Proof.
  destruct selector as [[mode a]|],t; cbn [runTest];
    rewrite ?fp_evalDemand, ?fp_runItem; reflexivity.
Qed.

Lemma fp_choosePartial d j owner body env selector q xs fallback found :
  choosePartial (footprintDesign d j) owner body env selector q xs fallback found =
  choosePartial d owner body env selector q xs fallback found.
Proof.
  revert found. induction xs as [|[t s] xs IH]; intro found; cbn [choosePartial]; [reflexivity|].
  rewrite fp_runTest. apply fp_next. intro hit.
  destruct hit, (exclusive q); try reflexivity; destruct found; auto.
Qed.

Lemma fp_visit d j dims index env :
  visit (footprintDesign d j) dims index env = visit d dims index env.
Proof.
  revert index env. induction dims; intros; cbn [visit]; [reflexivity|].
  change (symbol_table (footprintDesign d j)) with (symbol_table d).
  destruct (iterator_symbol a); [|apply IHdims].
  destruct (table_lookup symbol_id_eq_dec s (symbol_table d)); [|reflexivity].
  rewrite fp_packedAtb. destruct (packedAtb d (symbol_type s0)); auto.
Qed.

Lemma fp_visitPartial d j dims index env :
  visitPartial (footprintDesign d j) dims index env = visitPartial d dims index env.
Proof.
  revert index env. induction dims; intros; cbn [visitPartial]; [reflexivity|].
  change (symbol_table (footprintDesign d j)) with (symbol_table d).
  destruct (iterator_symbol a); [|apply IHdims].
  destruct (table_lookup symbol_id_eq_dec s (symbol_table d)); [|reflexivity].
  rewrite fp_packedAtb. destruct (packedAtb d (symbol_type s0)); auto.
Qed.

Lemma fp_execute d j owner body step n stmt env :
  execute (footprintDesign d j) owner body step n stmt env =
  execute d owner body step n stmt env.
Proof.
  assert (Branch : forall sel q cs e,
    branch (footprintDesign d j) owner body step sel q cs e =
    branch d owner body step sel q cs e).
  { intros. unfold branch. now rewrite fp_choosePartial. }
  assert (For : forall stop index e,
    forTest (footprintDesign d j) owner body stop index e =
    forTest d owner body stop index e).
  { intros. unfold forTest. destruct stop; [rewrite fp_evalDemand|]; reflexivity. }
  assert (Each : forall dims index e,
    eachTest (footprintDesign d j) dims index e =
    eachTest d dims index e).
  { intros. unfold eachTest. now rewrite fp_visitPartial. }
  assert (Loop : forall probe probe' command count index e,
    (forall index e, probe index e = probe' index e) ->
    iterate probe command count index e = iterate probe' command count index e).
  { intros probe probe' command count. induction count; intros index e Eq;
      cbn [iterate]; rewrite Eq; apply fp_next; intros [mid|]; try reflexivity.
    unfold followedBy. apply fp_next. intros [out ws]. destruct out; cbn; try reflexivity.
    now rewrite IHcount. }
  assert (Issue : forall e s kind,
    issueWrite (footprintDesign d j) owner body e s kind =
    issueWrite d owner body e s kind).
  { intros. unfold issueWrite. rewrite fp_capturePartialWrite.
    apply fp_next. intro w. destruct kind; [|reflexivity].
    now rewrite fp_store. }
  destruct stmt; cbn [execute]; rewrite ?fp_evalDemand, ?fp_asIndex, ?Branch, ?Issue;
    try reflexivity.
  - unfold declareLocal. change (symbol_table (footprintDesign d j)) with (symbol_table d).
    apply fp_next_congr; [|reflexivity].
    apply fp_next. intro decl.
    destruct (symbol_lifetime decl);
      repeat match goal with |- context [match ?init with Some _ => _ | None => _ end] => destruct init end;
      rewrite ?fp_evalDemand; reflexivity.
  - apply fp_next. intro v. apply fp_next. intro bits. apply Branch.
  - unfold followedBy. apply fp_next. intros [out ws]. destruct out; cbn; try reflexivity.
    rewrite (Loop _ _ _ _ _ _ (For _)). reflexivity.
  - apply Loop. apply Each.
  - repeat first [reflexivity | progress rewrite ?fp_asIndex |
      apply fp_next_congr | intro].
    destruct value; rewrite ?fp_evalDemand; reflexivity.
Qed.

Lemma fp_refines_antisym {A} (r s : Result A) :
  Refines r s -> Refines s r -> r = s.
Proof.
  intros RF RG. destruct r,s; unfold Refines in *;
    try reflexivity; first [apply RF; discriminate | symmetry; apply RG; discriminate].
Qed.

Lemma fp_runStmtPartial d j owner height x env :
  runStmtPartial (footprintDesign d j) owner height x env =
  runStmtPartial d owner height x env.
Proof.
  revert x env. induction height; intros; cbn [runStmtPartial]; [reflexivity|].
  rewrite fp_execute.
  assert (A : forall s e,
    Refines (runStmtPartial (footprintDesign d j) owner height s e)
      (runStmtPartial d owner height s e)).
  { intros. rewrite IHheight. apply refines_refl. }
  assert (B : forall s e,
    Refines (runStmtPartial d owner height s e)
      (runStmtPartial (footprintDesign d j) owner height s e)).
  { intros. rewrite IHheight. apply refines_refl. }
  assert (RA : forall f e,
    Refines (statementBody (runStmtPartial (footprintDesign d j) owner height) f e)
      (statementBody (runStmtPartial d owner height) f e)).
  { intros. unfold statementBody. rewrite IHheight. apply refines_refl. }
  assert (RB : forall f e,
    Refines (statementBody (runStmtPartial d owner height) f e)
      (statementBody (runStmtPartial (footprintDesign d j) owner height) f e)).
  { intros. unfold statementBody. rewrite IHheight. apply refines_refl. }
  exact (fp_refines_antisym _ _
    (flatHeight_execute d owner _ _ RA _ _ A height height x (Nat.le_refl _) env)
    (flatHeight_execute d owner _ _ RB _ _ B height height x (Nat.le_refl _) env)).
Qed.

Lemma fp_body d j owner h f e :
  statementBody (runStmtPartial (footprintDesign d j) owner h) f e =
  statementBody (runStmtPartial d owner h) f e.
Proof. unfold statementBody. now rewrite fp_runStmtPartial. Qed.

Lemma fp_runner_eval d owner (r t : Runner) env x :
  (forall f e, r f e = t f e) ->
  evalPartial d owner r env x = evalPartial d owner t env x.
Proof.
  intro E. apply fp_refines_antisym; apply flatHeight_eval;
    intros f e; rewrite E; apply refines_refl.
Qed.

Lemma fp_runner_demand d owner (r t : Runner) env x :
  (forall f e, r f e = t f e) ->
  evalDemand d owner r env x = evalDemand d owner t env x.
Proof. intro E. unfold evalDemand. now rewrite (fp_runner_eval d owner r t env x E). Qed.

Lemma fp_runner_window d owner (r t : Runner) env x :
  (forall f e, r f e = t f e) ->
  runWindow d owner r env x = runWindow d owner t env x.
Proof.
  intro E. destruct x; cbn [runWindow];
    rewrite ?(fp_runner_eval d owner r t env _ E); reflexivity.
Qed.

Lemma fp_runner_capture d owner (r t : Runner) env stmt :
  (forall f e, r f e = t f e) ->
  capturePartialWrite d owner r env stmt = capturePartialWrite d owner t env stmt.
Proof.
  intro E.
  assert (T : forall x, resolvePartialTarget d owner r env x = resolvePartialTarget d owner t env x).
  { intro x. apply fp_refines_antisym; apply flatHeight_target;
      intros f e; rewrite E; apply refines_refl. }
  assert (C : forall old ctx, runCompound d owner r env old ctx = runCompound d owner t env old ctx).
  { intros old ctx. apply fp_refines_antisym; apply flatHeight_compound;
      intros f e; rewrite E; apply refines_refl. }
  destruct stmt; cbn [capturePartialWrite]; try reflexivity;
    rewrite T; apply fp_next; intro addr; try reflexivity.
  unfold runRhs. match goal with a : Assignment |- _ => destruct (assignment_rhs a) end;
    rewrite ?(fp_runner_demand d owner r t env _ E), ?C; reflexivity.
Qed.

Lemma fp_evalAt d j owner h env x :
  evalPartial (footprintDesign d j) owner
    (statementBody (runStmtPartial (footprintDesign d j) owner h)) env x =
  evalPartial d owner (statementBody (runStmtPartial d owner h)) env x.
Proof. rewrite fp_evalPartial. apply fp_runner_eval. apply fp_body. Qed.

Lemma fp_exprAt d j owner h env x :
  evalDemand (footprintDesign d j) owner
    (statementBody (runStmtPartial (footprintDesign d j) owner h)) env x =
  evalDemand d owner (statementBody (runStmtPartial d owner h)) env x.
Proof. rewrite fp_evalDemand. apply fp_runner_demand. apply fp_body. Qed.

Lemma fp_windowAt d j owner h env x :
  runWindow (footprintDesign d j) owner
    (statementBody (runStmtPartial (footprintDesign d j) owner h)) env x =
  runWindow d owner (statementBody (runStmtPartial d owner h)) env x.
Proof. rewrite fp_runWindow. apply fp_runner_window. apply fp_body. Qed.

Lemma fp_captureAt d j owner h env stmt :
  capturePartialWrite (footprintDesign d j) owner
    (statementBody (runStmtPartial (footprintDesign d j) owner h)) env stmt =
  capturePartialWrite d owner (statementBody (runStmtPartial d owner h)) env stmt.
Proof. rewrite fp_capturePartialWrite. apply fp_runner_capture. apply fp_body. Qed.
