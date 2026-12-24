From Stdlib Require Import List Lia.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Core.Layout.
Require Import Cyclith.Check.Core.Aggregate.
Require Import Cyclith.Runtime.Comb.CombSettling Cyclith.Runtime.Comb.ConcreteComb.
Require Import Cyclith.Activation.Exec.Operands
  Cyclith.Activation.Exec.Eval
  Cyclith.Activation.Exec.Address
  Cyclith.Activation.Exec.Output
  Cyclith.Activation.Exec.Statement.
Require Import Cyclith.Runtime.Comb.ExternalComb.
Require Import Cyclith.Activation.Proofs.Stability.
Require Import Cyclith.Activation.Proofs.Eval.
Require Import Cyclith.Activation.Proofs.Operands.
Require Import Cyclith.Activation.Spec.Output
  Cyclith.Activation.Proofs.Output.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Exec.Deposit.
Require Import Cyclith.Activation.Spec.Eval
  Cyclith.Activation.Spec.Operands
  Cyclith.Activation.Spec.Statement
  Cyclith.Activation.Spec.Address.
Require Import Cyclith.Activation.Proofs.Statement
  Cyclith.Activation.Proofs.Address.
Import ListNotations.

Definition Completed {A} (r : Result A) := r = Missing \/ exists x, r = Done x.
Definition CompletedRefines {A} (a b : Result A) :=
  forall r, Completed r -> a = r -> b = r.

Lemma refines_completed {A} (a b : Result A) :
  Refines a b -> CompletedRefines a b.
Proof.
  intros H r C E. subst r. symmetry. apply H.
  destruct C as [->|[x ->]]; discriminate.
Qed.
Lemma completed_refl {A} (a : Result A) : CompletedRefines a a.
Proof. intros r C E; exact E. Qed.
Lemma completed_next {A B} (a b : Result A) (f g : A -> Result B) :
  CompletedRefines a b -> (forall x, CompletedRefines (f x) (g x)) ->
  CompletedRefines (next a f) (next b g).
Proof.
  intros H K r C E. destruct a; cbn in E.
  - rewrite (H (Done a) ltac:(right; eauto) eq_refl). exact (K a r C E).
  - rewrite (H Missing ltac:(left; reflexivity) eq_refl). exact E.
  - destruct C as [->|[x ->]]; discriminate.
  - destruct C as [->|[x ->]]; discriminate.
  - destruct C as [->|[x ->]]; discriminate.
Qed.

Lemma expressionRunner_more d owner h k : h <= k ->
  forall f e, Refines (expressionRunner d owner h f e)
    (expressionRunner d owner k f e).
Proof.
  intros L f e. unfold expressionRunner, statementBody.
  apply refines_next; [exact (execution_stable d owner h k (function_body f) e L)|intro; apply refines_refl].
Qed.

Local Ltac native_chains := repeat first
  [apply refines_refl
  |apply refines_expr; apply expressionRunner_more; assumption
  |apply target_more; apply expressionRunner_more; assumption
  |apply refines_next; [|intro]].

Lemma captureContinuous_more d owner h k env c : h <= k ->
  Refines (captureContinuous d owner h env c) (captureContinuous d owner k env c).
Proof. intro L. unfold captureContinuous. native_chains. Qed.

Lemma captureOutput_more d owner h k env binding value : h <= k ->
  Refines (captureOutput d owner (expressionRunner d owner h) env binding value)
    (captureOutput d owner (expressionRunner d owner k) env binding value).
Proof. intro L. destruct binding; cbn [captureOutput]; native_chains. Qed.

Lemma activate_more d h k p env : h <= k ->
  Refines (activate d h p env) (activate d k p env).
Proof. intro L. unfold activate. exact (execution_stable d (process_owner p) h k (process_body p) _ L). Qed.

Lemma processEffect_more d path h k p node : h <= k ->
  Refines (processEffect d path h p node) (processEffect d path k p node).
Proof.
  intro L. unfold processEffect. apply refines_next;
    [apply activate_more; exact L|intro; apply refines_refl].
Qed.

Lemma externalInput_more d parent child h k node e supplied row : h <= k ->
  Refines (externalInput d parent child h node e supplied row)
    (externalInput d parent child k node e supplied row).
Proof.
  intro L. unfold externalInput.
  apply refines_next; [apply refines_refl|intro q].
  apply refines_next; [apply refines_refl|intro binding].
  apply refines_next; [destruct binding; native_chains|intro; native_chains].
Qed.

Lemma externalOutput_more d parent h k path node e supplied outputs row : h <= k ->
  Refines (externalOutput d parent h path node e supplied outputs row)
    (externalOutput d parent k path node e supplied outputs row).
Proof.
  intro L. unfold externalOutput.
  do 4 (apply refines_next; [apply refines_refl|intro]).
  apply refines_next; [apply captureOutput_more; exact L|intro; apply refines_refl].
Qed.

Lemma hardErrors_zero_completed {A} (rs : list (Result A)) :
  CombSettling.hardErrors rs = 0 -> Forall Completed rs.
Proof.
  induction rs as [|r rs IH]; cbn [CombSettling.hardErrors]; intro H; constructor.
  - destruct r; cbn [CombSettling.hardRank] in H; try lia;
      unfold Completed; eauto.
  - apply IH. lia.
Qed.

Lemma finishIndependent_more {A} (xs ys : list (Result A)) :
  Forall2 Refines xs ys ->
  CompletedRefines (finishIndependent xs) (finishIndependent ys).
Proof.
  intro H. intros r C E.
  assert (Z : CombSettling.hardErrors xs = 0).
  { unfold finishIndependent in E.
    destruct (CombSettling.hardErrors xs) as [|[|[|n]]] eqn:Q; auto;
      destruct C as [->|[x ->]]; discriminate. }
  assert (XY : xs = ys).
  { pose proof (hardErrors_zero_completed xs Z) as F.
    clear E Z C r. induction H; inversion F; subst; auto.
    f_equal; [apply H; destruct H3 as [->|[v ->]]; discriminate|auto]. }
  now rewrite <- XY.
Qed.

Lemma externalCall_more d clocks etrs h k parent child path snapshot : h <= k ->
  CompletedRefines (externalCall d clocks etrs h parent child path snapshot)
    (externalCall d clocks etrs k parent child path snapshot).
Proof.
  intro L. unfold externalCall.
  apply completed_next; [apply completed_refl|intro box].
  destruct (externalInterface d clocks child box); [|apply completed_refl].
  do 3 (apply completed_next; [apply completed_refl|intro]).
  apply completed_next.
  - apply finishIndependent_more. induction (dataInputs d clocks child); cbn; constructor; auto.
    apply externalInput_more; exact L.
  - intro inputs. apply completed_next; [|intro; apply completed_refl].
    apply finishIndependent_more. induction (dataOutputs d child); cbn; constructor; auto.
    apply externalOutput_more; exact L.
Qed.

Theorem externalCall_stable d clocks etrs parent child path snapshot h k result :
  h <= k -> externalCall d clocks etrs h parent child path snapshot = Done result ->
  externalCall d clocks etrs k parent child path snapshot = Done result.
Proof. intros L E. eapply externalCall_more; [exact L|right; eauto|exact E]. Qed.

Lemma driver_more d clocks etrs dr s h k : h <= k ->
  CompletedRefines (runDriver d h (externalDriver d clocks etrs) dr s)
    (runDriver d k (externalDriver d clocks etrs) dr s).
Proof.
  intro L. unfold runDriver. apply completed_next; [apply completed_refl|intro node].
  destruct (driver_body dr).
  - apply refines_completed. apply refines_next;
      [apply captureContinuous_more; exact L|intro; apply refines_refl].
  - apply completed_next; [apply completed_refl|intro p].
    apply refines_completed. apply processEffect_more; exact L.
  - apply refines_completed.
    do 2 (apply refines_next; [apply refines_refl|intro]).
    apply refines_next; [destruct binding; cbn; native_chains|intro; native_chains].
  - apply refines_completed.
    do 3 (apply refines_next; [apply refines_refl|intro]).
    apply refines_next; [apply captureOutput_more; exact L|intro; apply refines_refl].
  - unfold externalDriver. apply completed_next;
      [apply externalCall_more; exact L|intro; apply completed_refl].
Qed.

Theorem driver_stable d clocks etrs dr s h k r :
  h <= k -> (r = Missing \/ exists w, r = Done w) ->
  runDriver d h (externalDriver d clocks etrs) dr s = r ->
  runDriver d k (externalDriver d clocks etrs) dr s = r.
Proof. intros L C E. exact (driver_more d clocks etrs dr s h k L r C E). Qed.

(* Completed observations are the union of the actual native approximants,
   not an arbitrary external evaluator or a user-supplied semantic hook.
   In particular this relation never certifies budget exhaustion. *)
Definition NativeDriver d clocks etrs dr snapshot result :=
  result <> Exhausted /\ exists h,
    runDriver d h (externalDriver d clocks etrs) dr snapshot = result.

Theorem nativeDriver_exact d clocks etrs dr snapshot result : Completed result ->
  (NativeDriver d clocks etrs dr snapshot result <->
   exists h, forall k, h <= k ->
     runDriver d k (externalDriver d clocks etrs) dr snapshot = result).
Proof.
  intro C. split.
  - intros [_ [h E]]. exists h. intros k L. eapply driver_stable; eauto.
  - intros [h E]. split.
    + destruct C as [->|[v ->]]; discriminate.
    + exists h. apply E. lia.
Qed.

Theorem nativeDriver_sound d clocks etrs dr snapshot h result :
  result <> Exhausted ->
  runDriver d h (externalDriver d clocks etrs) dr snapshot = result ->
  NativeDriver d clocks etrs dr snapshot result.
Proof. intros N E. split; [exact N|exists h; exact E]. Qed.

Theorem nativeDriver_completed_deterministic d clocks etrs dr snapshot a b :
  Completed a -> Completed b ->
  NativeDriver d clocks etrs dr snapshot a ->
  NativeDriver d clocks etrs dr snapshot b -> a = b.
Proof.
  intros A B [_ [h H]] [_ [k K]].
  pose proof (driver_stable d clocks etrs dr snapshot h (h+k) a ltac:(lia) A H).
  pose proof (driver_stable d clocks etrs dr snapshot k (h+k) b ltac:(lia) B K).
  congruence.
Qed.

Definition NativeExternalCall d clocks etrs parent child path snapshot result :=
  result <> Exhausted /\ exists h,
    externalCall d clocks etrs h parent child path snapshot = result.

Theorem nativeExternalCall_exact d clocks etrs parent child path snapshot result :
  Completed result ->
  (NativeExternalCall d clocks etrs parent child path snapshot result <->
   exists h, forall k, h <= k ->
     externalCall d clocks etrs k parent child path snapshot = result).
Proof.
  intro C. split.
  - intros [_ [h E]]. exists h. intros k L.
    exact (externalCall_more d clocks etrs h k parent child path snapshot L result C E).
  - intros [h E]. split.
    + destruct C as [->|[v ->]]; discriminate.
    + exists h. apply E. lia.
Qed.

(* Unlike ReturnTree/FiniteEval, FunctionStep (Derives ... h) includes all
   native function statements, including local declarations and loops. *)
Lemma expressionRunner_exact d owner h f env out :
  expressionRunner d owner h f env = Done out <->
  FunctionStep (Derives d owner h) f env out.
Proof.
  unfold expressionRunner, statementBody, FunctionStep. rewrite next_done.
  split.
  - intros [[exit writes] [E F]]. cbn in F.
    destruct writes; [|discriminate]. inversion F; subst.
    now apply statement_exact in E.
  - intro E. apply statement_exact in E.
    exists (out, []). split; [exact E|reflexivity].
Qed.

Definition NativeExpression d owner env x v :=
  exists h, Eval d owner (FunctionStep (Derives d owner h)) env x v.

Theorem nativeExpression_exact d owner env x v :
  NativeExpression d owner env x v <->
  exists h, runExpr d owner (expressionRunner d owner h) env x = Done v.
Proof.
  unfold NativeExpression. apply ex_iff_morphism. intro h.
  symmetry. apply expression_exact. apply expressionRunner_exact.
Qed.

Theorem nativeExpression_eventually d owner env x v :
  NativeExpression d owner env x v <->
  exists h, forall k, h <= k ->
    runExpr d owner (expressionRunner d owner k) env x = Done v.
Proof.
  rewrite nativeExpression_exact. split.
  - intros [h E]. exists h. intros k L.
    pose proof (refines_expr d owner _ _ env x (expressionRunner_more d owner h k L)) as R.
    unfold Refines in R. rewrite <- R; [exact E|rewrite E; discriminate].
  - intros [h E]. exists h. apply E. lia.
Qed.

Definition NativeTarget d owner env target a := exists h,
  Resolves d owner (FunctionStep (Derives d owner h)) env target a.

Theorem nativeTarget_exact d owner env target a :
  NativeTarget d owner env target a <-> exists h,
  resolveTarget d owner (expressionRunner d owner h) env target = Done a.
Proof.
  unfold NativeTarget. apply ex_iff_morphism. intro h.
  symmetry. apply target_exact. apply expressionRunner_exact.
Qed.

Theorem nativeProcess_exact d p env out writes :
  FiniteExecution d (process_owner p) (process_body p) (freshFrame env) out writes <->
  exists h, activate d h p env = Done (out,writes).
Proof.
  unfold FiniteExecution, activate. apply ex_iff_morphism. intro h.
  symmetry. apply statement_exact.
Qed.

(* These bridges apply uniformly to every expression/target used by continuous,
   input, output and external drivers; none restricts the syntax of functions. *)
Theorem driver_expression_completes d owner h env x v :
  runExpr d owner (expressionRunner d owner h) env x = Done v ->
  NativeExpression d owner env x v.
Proof. intro E. apply nativeExpression_exact. exists h. exact E. Qed.

Theorem driver_target_completes d owner h env x a :
  resolveTarget d owner (expressionRunner d owner h) env x = Done a ->
  NativeTarget d owner env x a.
Proof. intro E. apply nativeTarget_exact. exists h. exact E. Qed.

Theorem continuous_completes d owner h env c a v :
  captureContinuous d owner h env c = Done (a,v) ->
  NativeTarget d owner env (continuous_target c) a /\
  NativeExpression d owner env (continuous_value c) v /\
  exists after, store env a v = Done after.
Proof.
  unfold captureContinuous. rewrite next_done.
  intros [a' [A E]]. apply next_done in E. destruct E as [v' [V E]].
  apply next_done in E. destruct E as [after [S E]]. inversion E; subst.
  split; [eapply driver_target_completes; eauto|].
  split; [eapply driver_expression_completes; eauto|eauto].
Qed.

(* Cyclith's original FiniteEval remains available for its distinct, direct-return
   evaluator. It must not be confused with general statement-body activation. *)
Theorem returnTree_finiteEval_exact d owner env x v :
  FiniteEval d owner env x v <->
  exists h, forall k, h <= k -> evaluate d owner k env x = Done v.
Proof. exact (finite_exact d owner env x v). Qed.

Definition NativeOutputTransfer d parent env binding value write := exists h,
  OutputTransfer d parent (FunctionStep (Derives d parent h)) env binding value write.

Theorem nativeOutputTransfer_exact d parent env binding value write :
  NativeOutputTransfer d parent env binding value write <-> exists h,
  captureOutput d parent (expressionRunner d parent h) env binding value = Done write.
Proof.
  unfold NativeOutputTransfer. apply ex_iff_morphism. intro h.
  symmetry. apply transfer_exact. apply expressionRunner_exact.
Qed.

Theorem externalInput_completes d parent child h node e supplied row kv :
  externalInput d parent child h node e supplied row = Done kv ->
  exists q binding value,
    namedPort supplied (port_name (snd row)) = Some q /\
    bindingFor e (fst row) = Some binding /\
    (match binding with
     | InputValue x => NativeExpression d parent (enter node) x value
     | InputDefault x => NativeExpression d child emptyEnv x value
     | _ => False end) /\
    checked (comb_port_layout q) value = Done (snd kv) /\
    fst kv = comb_port_symbol q.
Proof.
  unfold externalInput. rewrite next_done. intros [q [Q E]].
  apply require_done in Q. apply next_done in E. destruct E as [binding [B E]].
  apply require_done in B. apply next_done in E. destruct E as [value [V E]].
  apply next_done in E. destruct E as [v [C E]]. inversion E; subst kv.
  exists q, binding, value. repeat split; try assumption; try reflexivity.
  destruct binding; try discriminate; eapply driver_expression_completes; eauto.
Qed.

Theorem externalOutput_completes d parent h path node e supplied outputs row ws :
  externalOutput d parent h path node e supplied outputs row = Done ws ->
  exists q raw value binding write,
    namedPort supplied (port_name (snd row)) = Some q /\
    fetch (lookup (enter outputs) (InstanceSlot (comb_port_symbol q))) = Done raw /\
    checked (comb_port_layout q) raw = Done value /\
    bindingFor e (fst row) = Some binding /\
    NativeOutputTransfer d parent (enter node) binding value write /\
    (match write with
     | None => ws = []
     | Some (a,v) => ws = [scoped path a v] /\
         exists after, store (enter node) a v = Done after end).
Proof.
  unfold externalOutput. rewrite next_done. intros [q [Q E]].
  apply require_done in Q. apply next_done in E. destruct E as [raw [R E]].
  apply next_done in E. destruct E as [value [V E]].
  apply next_done in E. destruct E as [binding [B E]]. apply require_done in B.
  apply next_done in E. destruct E as [write [W E]].
  exists q,raw,value,binding,write. repeat split; try assumption.
  - apply nativeOutputTransfer_exact. exists h. exact W.
  - destruct write as [[a v]|].
    + apply next_done in E. destruct E as [after [S E]]. inversion E; subst.
      split; [reflexivity|eauto].
    + inversion E; reflexivity.
Qed.

Theorem inputValue_completes d clocks etrs path parent child id x snapshot ws h :
  runDriver d h (externalDriver d clocks etrs)
    (Build_LocatedDriver path (InputDriver parent child id (InputValue x))) snapshot = Done ws ->
  exists node p l value,
    descend path snapshot = Some node /\
    table_lookup port_id_eq_dec id (port_table d) = Some p /\
    shapeOf d (port_type p) = Some l /\
    NativeExpression d parent (enter node) x value /\
    checked l value = Done value /\
    ws = [scoped (path ++ [child]) (RootAt l (InstanceSlot (port_internal p))) value].
Proof.
  unfold runDriver; cbn [driver_path driver_body]. rewrite next_done.
  intros [node [N E]]. apply require_done in N.
  apply next_done in E. destruct E as [p [P E]]. apply require_done in P.
  apply next_done in E. destruct E as [l [L E]]. apply require_done in L.
  apply next_done in E. destruct E as [raw [R E]].
  apply next_done in E. destruct E as [value [V E]].
  apply checked_done in V. destruct V as [-> F]. inversion E; subst ws.
  exists node,p,l,value. repeat split; try assumption; try reflexivity.
  - eapply driver_expression_completes; eauto.
  - apply checked_done. auto.
Qed.

Theorem inputDefault_completes d clocks etrs path parent child id x snapshot ws h :
  runDriver d h (externalDriver d clocks etrs)
    (Build_LocatedDriver path (InputDriver parent child id (InputDefault x))) snapshot = Done ws ->
  exists node sub p l value,
    descend path snapshot = Some node /\ HMap.child node child = Some sub /\
    table_lookup port_id_eq_dec id (port_table d) = Some p /\
    shapeOf d (port_type p) = Some l /\
    NativeExpression d child (enter sub) x value /\
    checked l value = Done value /\
    ws = [scoped (path ++ [child]) (RootAt l (InstanceSlot (port_internal p))) value].
Proof.
  unfold runDriver; cbn [driver_path driver_body]. rewrite next_done.
  intros [node [N E]]. apply require_done in N.
  apply next_done in E. destruct E as [p [P E]]. apply require_done in P.
  apply next_done in E. destruct E as [l [L E]]. apply require_done in L.
  apply next_done in E. destruct E as [raw [R E]].
  apply next_done in R. destruct R as [sub [S R]]. apply require_done in S.
  apply next_done in E. destruct E as [value [V E]].
  apply checked_done in V. destruct V as [-> F]. inversion E; subst ws.
  exists node,sub,p,l,value. repeat split; try assumption; try reflexivity.
  - eapply driver_expression_completes; eauto.
  - apply checked_done. auto.
Qed.

Theorem outputDriver_completes d clocks etrs path parent child id binding snapshot ws h :
  runDriver d h (externalDriver d clocks etrs)
    (Build_LocatedDriver path (OutputDriver parent child id binding)) snapshot = Done ws ->
  exists node sub p value write,
    descend path snapshot = Some node /\
    table_lookup port_id_eq_dec id (port_table d) = Some p /\
    HMap.child node child = Some sub /\
    fetch (lookup (enter sub) (InstanceSlot (port_internal p))) = Done value /\
    NativeOutputTransfer d parent (enter node) binding value write /\
    (match write with
     | None => ws = []
     | Some (a,v) => ws = [scoped path a v] /\
         exists after, store (enter node) a v = Done after end).
Proof.
  unfold runDriver; cbn [driver_path driver_body]. rewrite next_done.
  intros [node [N E]]. apply require_done in N.
  apply next_done in E. destruct E as [p [P E]]. apply require_done in P.
  apply next_done in E. destruct E as [sub [S E]]. apply require_done in S.
  apply next_done in E. destruct E as [value [V E]].
  apply next_done in E. destruct E as [write [W E]].
  exists node,sub,p,value,write. repeat split; try assumption.
  - apply nativeOutputTransfer_exact. exists h. exact W.
  - destruct write as [[a v]|].
    + apply next_done in E. destruct E as [after [T E]]. inversion E; subst.
      split; [reflexivity|eauto].
    + inversion E; reflexivity.
Qed.

Theorem processDriver_completes d clocks etrs path id snapshot ws h :
  runDriver d h (externalDriver d clocks etrs)
    (Build_LocatedDriver path (ProcessDriver id)) snapshot = Done ws ->
  exists node p out writes,
    descend path snapshot = Some node /\
    table_lookup process_id_eq_dec id (process_table d) = Some p /\
    FiniteExecution d (process_owner p) (process_body p)
      (freshFrame (enter node)) out writes.
Proof.
  unfold runDriver; cbn [driver_path driver_body]. rewrite next_done.
  intros [node [N E]]. apply require_done in N.
  apply next_done in E. destruct E as [p [P E]]. apply require_done in P.
  unfold processEffect in E. apply next_done in E.
  destruct E as [[out writes] [A E]].
  exists node,p,out,writes. repeat split; try assumption.
  apply nativeProcess_exact. exists h. exact A.
Qed.

Theorem externalDriver_completes d clocks etrs path parent child snapshot ws h :
  runDriver d h (externalDriver d clocks etrs)
    (Build_LocatedDriver path (ExternalDriver parent child)) snapshot = Done ws ->
  exists node update,
    descend path snapshot = Some node /\
    NativeExternalCall d clocks etrs parent child path snapshot (Done (update,ws)).
Proof.
  unfold runDriver; cbn [driver_path driver_body]. rewrite next_done.
  intros [node [N E]]. apply require_done in N.
  unfold externalDriver in E. apply next_done in E.
  destruct E as [[update writes] [C E]]. inversion E; subst writes.
  exists node,update. split; [exact N|]. split; [discriminate|exists h; exact C].
Qed.

Theorem continuousDriver_completes d clocks etrs path owner c snapshot ws h :
  runDriver d h (externalDriver d clocks etrs)
    (Build_LocatedDriver path (ContinuousDriver owner c)) snapshot = Done ws ->
  exists node a v,
    descend path snapshot = Some node /\
    NativeTarget d owner (enter node) (continuous_target c) a /\
    NativeExpression d owner (enter node) (continuous_value c) v /\
    (exists after, store (enter node) a v = Done after) /\
    ws = [scoped path a v].
Proof.
  unfold runDriver; cbn [driver_path driver_body]. rewrite next_done.
  intros [node [N E]]. apply require_done in N.
  apply next_done in E. destruct E as [[a v] [C E]]. inversion E; subst ws.
  apply continuous_completes in C. destruct C as [T [V S]].
  exists node,a,v. auto.
Qed.

Lemma finishIndependent_done {A} (rs : list (Result A)) xs :
  finishIndependent rs = Done xs <-> rs = map Done xs.
Proof.
  split.
  - unfold finishIndependent.
    destruct (CombSettling.hardErrors rs) as [|[|[|n]]] eqn:H; try discriminate.
    revert xs. induction rs as [|r rs IH]; intros xs E; cbn [collect] in E.
    + inversion E. reflexivity.
    + apply next_done in E. destruct E as [x [R E]]. cbn in R. subst r.
      apply next_done in E. destruct E as [tail [T E]]. inversion E; subst xs.
      cbn [CombSettling.hardErrors CombSettling.hardRank] in H.
      cbn. f_equal. apply IH; assumption.
  - intro E. subst rs. unfold finishIndependent.
    assert (H : CombSettling.hardErrors (map (@Done A) xs) = 0).
    { induction xs; cbn; auto. }
    rewrite H. induction xs; cbn [map collect next]; [reflexivity|now rewrite IHxs].
Qed.

(* An opaque call is still the actual named-interface computation. The
   unbounded observation does not replace its step by an assumed relation. *)
Theorem externalCall_completes d clocks etrs h parent child path snapshot update ws :
  externalCall d clocks etrs h parent child path snapshot = Done (update,ws) ->
  exists box node opaque e inputs writes,
    etrs child = Some box /\ externalInterface d clocks child box = true /\
    descend path snapshot = Some node /\ HMap.child node child = Some opaque /\
    entry d child = Some e /\
    map (externalInput d parent child h node e (comb_inputs box))
      (dataInputs d clocks child) = map Done inputs /\
    let result := comb_step box (packInputs inputs) opaque in
    map (externalOutput d parent h path node e (comb_outputs box) (snd result))
      (dataOutputs d child) = map Done writes /\
    update = fst result /\ ws = concat writes.
Proof.
  unfold externalCall. rewrite next_done. intros [box [B E]]. apply require_done in B.
  destruct (externalInterface d clocks child box) eqn:I; [|discriminate].
  apply next_done in E. destruct E as [node [N E]]. apply require_done in N.
  apply next_done in E. destruct E as [opaque [O E]]. apply require_done in O.
  apply next_done in E. destruct E as [e [D E]]. apply require_done in D.
  apply next_done in E. destruct E as [inputs [IN E]].
  apply next_done in E. destruct E as [writes [OUT E]]. inversion E; subst.
  apply finishIndependent_done in IN,OUT.
  exists box,node,opaque,e,inputs,writes. repeat split; try assumption; reflexivity.
Qed.
