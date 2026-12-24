From Stdlib Require Import Lia FMapPositive.
Require Import Cyclith.Check.Core.CoreWF.
From Cyclith.Activation.Exec Require Import SzBits Value HMap Operands Operators Eval Address Deposit Assignment Control Statement.
From Cyclith.Activation.Spec Require Import Storage Operands Operators Control.
Require Import Cyclith.Activation.Proofs.Eval.
Require Import Cyclith.Activation.Proofs.Operands.
Require Import Cyclith.Activation.Proofs.Stability.
Import ListNotations.

(* A function can observe nonlocals only through their static payloads. *)
Definition OwnerFree d u := match u with
  | Ref _ i => forall s, table_lookup symbol_id_eq_dec i (symbol_table d) = Some s ->
      static_value s = None -> forall j, symbol_owner s <> InstanceOwner j
  | _ => True end.
Definition FreeUses d := Forall (OwnerFree d).

Lemma free_app d xs ys : FreeUses d (xs ++ ys) <-> FreeUses d xs /\ FreeUses d ys.
Proof. apply Forall_app. Qed.

Lemma function_free d : WF d -> forall fn f,
  table_lookup function_id_eq_dec fn (function_table d) = Some f ->
  FreeUses d (functionUses f).
Proof.
  intros W fn f F. destruct W as [T [_ [_ [_ [_ [_ [_ [FS _]]]]]]]].
  apply lookup_in in F. rewrite Forall_forall in FS. specialize (FS _ F).
  unfold WFFunction in FS. destruct FS as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [U _]]]]]]]]]]]].
  unfold UsesOK in U. apply Forall_forall. intros u M.
  rewrite Forall_forall in U. specialize (U _ M). destruct u as [k i| |]; cbn [OwnerFree]; auto.
  destruct U as [s [S V]]. intros t L N j.
  destruct T as [_ [_ [US _]]].
  apply (lookup_spec symbol_id_eq_dec _ _ _ US) in S. rewrite L in S. injection S as <-.
  destruct V as [[O _]|[_ [[c C] _]]]; congruence.
Qed.

Definition Completes {A} (x y : Result A) := forall v, x = Done v -> y = Done v.
Lemma completes_refl {A} (x : Result A) : Completes x x.
Proof. intros v H. exact H. Qed.
Lemma completes_next {A B} (x y : Result A) (f g : A -> Result B) :
  Completes x y -> (forall a, Completes (f a) (g a)) -> Completes (next x f) (next y g).
Proof.
  intros X F v H. apply next_done in H. destruct H as [a [E B0]]. rewrite (X _ E). now apply F.
Qed.

Lemma free_labels d k ls : FreeUses d (flat_map (fun l => match l with
  | ValueLabel x => refs (Some k) x | _ => [] end) ls) ->
  Forall (fun l => match l with ValueLabel x => FreeUses d (refs (Some k) x) | _ => True end) ls.
Proof.
  induction ls as [|l tail IH]; cbn; intro F; [constructor|]. destruct l; cbn in *.
  - apply free_app in F. constructor; [exact (proj1 F)|now apply IH, (proj2 F)].
  - constructor; auto.
Qed.

Lemma free_read d a b env i l : OwnerFree d (Ref None i) ->
  runRead d a env i l = runRead d b env i l.
Proof.
  intro H. unfold runRead. destruct (table_lookup _ _ _) as [s|] eqn:S; [|reflexivity].
  cbn [require next]. destruct (static_value s) eqn:C; [reflexivity|].
  specialize (H _ S C). unfold slotOf. destruct (symbol_owner s) eqn:O;
    try (exfalso; apply (H instance); reflexivity); reflexivity.
Qed.
Lemma free_destination d a b i : OwnerFree d (Ref None i) ->
  destination d a i = destination d b i.
Proof.
  intro H. unfold destination. destruct (table_lookup _ _ _) as [s|] eqn:S; [|reflexivity].
  cbn [require next]. destruct (static_value s) eqn:C; [reflexivity|].
  specialize (H _ S C). unfold slotOf. destruct (symbol_owner s) eqn:O;
    try (exfalso; apply (H instance); reflexivity); reflexivity.
Qed.

Section OwnerChange.
Context (d : TypedDesign) (a b : InstanceId) (r t : Runner)
  (R : forall fn f e, table_lookup function_id_eq_dec fn (function_table d) = Some f -> r f e = t f e).
Lemma free_invoke fn vs : invoke d r fn vs = invoke d t fn vs.
Proof.
  unfold invoke. destruct (table_lookup _ _ _) as [f|] eqn:F; [|reflexivity].
  cbn [require next]. destruct (function_lifetime f); [reflexivity|].
  destruct (Nat.eqb _ _); [rewrite (R _ _ _ F)|]; reflexivity.
Qed.
Lemma free_expr env x k : FreeUses d (refs k x) ->
  runExpr d a r env x = runExpr d b t env x.
Proof.
  induction x using Expr_mut with
    (P0 := fun xs => FreeUses d (argRefs k xs) -> runArgs d a r env xs = runArgs d b t env xs)
    (P1 := fun s => FreeUses d (indexRefs k s) -> runWindow d a r env s = runWindow d b t env s);
    cbn [refs argRefs indexRefs runExpr runArgs runWindow];
    fold (runExpr d a r env) (runExpr d b t env)
      (runArgs d a r env) (runArgs d b t env)
      (runWindow d a r env) (runWindow d b t env);
    rewrite ?free_app; intros H; try reflexivity.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: try match goal with I : FreeUses _ _ -> _ = _ |- _ => rewrite (I ltac:(assumption)) end.
  all: try match goal with I : FreeUses _ _ -> _ = _ |- _ => rewrite (I ltac:(assumption)) end.
  all: try match goal with I : FreeUses _ _ -> _ = _ |- _ => rewrite (I ltac:(assumption)) end.
  all: try reflexivity.
  - inversion H; subst. destruct (shapeOf d (exprType (ERead ann symbol))) as [l|]; [|reflexivity].
    cbn [require next]. rewrite (free_read d a b env symbol l H2). reflexivity.
  - inversion H; subst.
    match goal with I : FreeUses _ _ -> _ = _ |- _ => rewrite (I ltac:(assumption)) end.
    match goal with |- context [require ?q] => destruct q as [l|] end; [|reflexivity].
    cbn [require next]. match goal with |- context [runArgs d b t env ?xs] => destruct (runArgs d b t env xs) end; cbn [next]; try reflexivity.
    rewrite free_invoke. reflexivity.
Qed.
End OwnerChange.

Section FreeExecution.
Context (d : TypedDesign) (a b : InstanceId) (r t : Runner)
  (R : forall fn f e, table_lookup function_id_eq_dec fn (function_table d) = Some f -> r f e = t f e).
Local Ltac expr := match goal with H : FreeUses d (refs ?k ?x) |- _ =>
  rewrite (free_expr d a b r t R _ x k H) end.
Lemma free_window env s k : FreeUses d (indexRefs k s) ->
  runWindow d a r env s = runWindow d b t env s.
Proof. destruct s; cbn [indexRefs runWindow]; fold (runExpr d a r env) (runExpr d b t env); intro H; try expr; reflexivity. Qed.
Lemma free_target env x k : FreeUses d (refs k (targetView x)) ->
  resolveTarget d a r env x = resolveTarget d b t env x.
Proof.
  induction x using LValue_mut with (P0 := fun xs => FreeUses d (argRefs k (targetViews xs)) ->
    resolveTargets d a r env xs = resolveTargets d b t env xs);
    cbn [targetView targetViews refs argRefs resolveTarget resolveTargets];
    fold (resolveTarget d a r env) (resolveTarget d b t env)
      (resolveTargets d a r env) (resolveTargets d b t env);
    rewrite ?free_app; intro H; try reflexivity.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: try match goal with I : FreeUses _ _ -> _ = _ |- _ => rewrite (I ltac:(assumption)) end.
  all: try match goal with I : FreeUses _ _ -> _ = _ |- _ => rewrite (I ltac:(assumption)) end.
  all: try reflexivity.
  - inversion H; subst. match goal with |- context [require ?q] => destruct q end; cbn [require next]; try reflexivity.
    match goal with F : OwnerFree d (Ref _ ?i) |- _ => rewrite (free_destination d a b i F) end. reflexivity.
  - match goal with |- context [require ?q] => destruct q end; cbn [require next]; try reflexivity.
    match goal with |- context [resolveTarget d b t env ?y] => destruct (resolveTarget d b t env y) end;
      cbn [next]; try reflexivity.
    match goal with F : FreeUses d (indexRefs ?j ?s) |- _ => rewrite (free_window env s j F) end. reflexivity.
Qed.
Lemma free_compound env old ctx ann x k : FreeUses d (refs k (compoundView ann x ctx)) ->
  runCompound d a r env old ctx = runCompound d b t env old ctx.
Proof.
  induction ctx; cbn [compoundView conversionView refs runCompound]; rewrite ?free_app; intro H.
  - destruct H. unfold atType. expr. reflexivity.
  - unfold castResult, atType. now rewrite (IHctx H).
Qed.
Lemma free_capture env s k : FreeUses d (stmtUses k s) ->
  captureWrite d a r env s = captureWrite d b t env s.
Proof.
  destruct s; cbn [stmtUses captureWrite]; rewrite ?free_app; intro H; try reflexivity.
  - destruct H as [A B]. rewrite (free_target _ _ _ A).
    destruct (resolveTarget d b t env (assignment_target assignment)); cbn [next]; try reflexivity.
    unfold runRhs. destruct (assignment_rhs assignment) eqn:Q.
    + unfold rhsView in B. rewrite Q in B. expr. reflexivity.
    + unfold rhsView in B. rewrite Q in B. rewrite (free_compound _ _ _ _ _ _ B). reflexivity.
  - rewrite (free_target _ _ _ H). reflexivity.
Qed.
Definition TestFree k test := match test with
  | Guard x => FreeUses d (refs k x)
  | Labels ls => Forall (fun l => match l with ValueLabel x => FreeUses d (refs k x) | _ => True end) (items ls) end.
Lemma free_test env sel test k : TestFree k test ->
  runTest d a r env sel test = runTest d b t env sel test.
Proof.
  destruct sel as [[mode v]|],test; cbn [TestFree runTest]; intro H; try reflexivity.
  - match type of H with Forall _ ?ls => generalize dependent ls end. intros ls H. induction H; cbn [runItem]; [reflexivity|].
    assert (L : runLabel d a r env mode v x = runLabel d b t env mode v x).
    { destruct mode,x; cbn [runLabel]; try reflexivity. expr. reflexivity. }
    now rewrite L,IHForall.
  - expr. reflexivity.
Qed.
Lemma free_choose env sel q xs fallback found k : Forall (fun p => TestFree k (fst p)) xs ->
  choose d a r env sel q xs fallback found = choose d b t env sel q xs fallback found.
Proof.
  intro H. revert found. induction H as [|[test s] tail H T IH]; intro found; cbn [choose]; [reflexivity|].
  cbn [fst] in H. rewrite (free_test _ _ _ _ H).
  repeat rewrite IH. reflexivity.
Qed.
End FreeExecution.

Definition StmtFree d s := forall k, FreeUses d (stmtUses k s).
Definition ChoiceFree d k (cs : Choices) :=
  Forall (fun p => TestFree d k (fst p) /\ StmtFree d (snd p)) (fst cs) /\
  (forall s, snd cs = Some s -> StmtFree d s).

Lemma free_scope d k j x : FreeUses d (refs k x) -> FreeUses d (refs j x).
Proof.
  induction x using Expr_mut with
    (P0 := fun xs => FreeUses d (argRefs k xs) -> FreeUses d (argRefs j xs))
    (P1 := fun s => FreeUses d (indexRefs k s) -> FreeUses d (indexRefs j s));
    cbn [refs argRefs indexRefs]; rewrite ?free_app; intros H;
    repeat match goal with H : _ /\ _ |- _ => destruct H end; auto.
  - inversion H; subst. constructor; auto.
  - inversion H; subst. constructor; auto.
  apply IHx. exact H3.
Qed.
Lemma free_stmt_scope d s k : FreeUses d (stmtUses k s) -> StmtFree d s.
Proof.
  revert k. induction s using Stmt_mut with
    (P0 := fun xs => forall k, FreeUses d (seqUses k xs) -> forall j, FreeUses d (seqUses j xs))
    (P1 := fun xs => forall k, FreeUses d (armUses k xs) -> forall j, FreeUses d (armUses j xs));
    intros k F j; cbn [stmtUses seqUses armUses optionalRefs] in *;
    rewrite ?free_app in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    try solve [assumption | constructor | intuition eauto using free_scope].
  all: try match goal with v : option Expr |- _ => destruct v; cbn [optionalRefs] in *; eauto using free_scope end.
  all: try match goal with v : option Stmt |- _ => destruct v; cbn in *; intuition eauto using free_scope end.
  all: try match goal with H : FreeUses _ (Enter _ _ :: _) |- _ => inversion H; subst; constructor; auto end.
  all: unfold StmtFree in *; rewrite ?free_app in *; try match goal with H : option_all _ _ _ |- _ => inversion H; subst end; intuition eauto using free_scope.
  - apply free_app in H2. apply free_app. split; [eapply free_scope; exact (proj1 H2)|exact (proj2 H2)].
  - apply Forall_forall. intros u M. apply in_flat_map in M. destruct M as [l [L M]].
  destruct l; cbn in M; [|contradiction].
  match goal with F : FreeUses _ (flat_map _ _) |- _ =>
    pose proof (proj1 (Forall_forall _ _) F) as A end.
  assert (B : FreeUses d (refs (Some k) expr)).
  { apply Forall_forall. intros v V. apply A. apply in_flat_map. exists (ValueLabel expr). auto. }
  exact (proj1 (Forall_forall _ _) (free_scope d _ _ _ B) _ M).
Qed.

Lemma alternatives_free d s k : FreeUses d (stmtUses k s) -> ChoiceFree d (Some k) (alternatives s).
Proof.
  revert k. induction s using Stmt_mut with (P0 := fun _ => True) (P1 := fun _ => True);
    try exact I; intros k F; try solve [split; [constructor|intros z E; injection E as <-; now apply (free_stmt_scope d _ k)]].
  destruct qualifier; try solve [split; [constructor|intros z E; injection E as <-; now apply (free_stmt_scope d _ k)]].
  cbn [stmtUses] in F. rewrite free_app,free_app in F. destruct F as [X [Y Z]].
  cbn [alternatives prependTest ChoiceFree fst snd]. split.
  - constructor; [split; [exact X|now apply (free_stmt_scope d _ k)]|].
    destruct else_branch as [s0|]; [|constructor].
    inversion H; subst. match goal with I : forall k, _ -> ChoiceFree _ _ _ |- _ => exact (proj1 (I k Z)) end.
  - destruct else_branch as [s0|]; cbn; [|discriminate].
    inversion H; subst. match goal with I : forall k, _ -> ChoiceFree _ _ _ |- _ => exact (proj2 (I k Z)) end.
Qed.
Lemma branches_free d k x yes no : FreeUses d (refs (Some k) x) ->
  FreeUses d (stmtUses k yes) -> (match no with Some s => FreeUses d (stmtUses k s) | None => True end) ->
  ChoiceFree d (Some k) (branches x yes no).
Proof.
  intros X Y Z. unfold branches,prependTest. destruct no as [s|].
  - destruct (alternatives_free d s k Z) as [A B]. split; cbn; auto.
    constructor; [split; [exact X|now apply (free_stmt_scope d _ k)]|exact A].
  - split; cbn; [constructor; [split; [exact X|now apply (free_stmt_scope d _ k)]|constructor]|discriminate].
Qed.
Lemma cases_free d k arms : FreeUses d (armUses k arms) -> ChoiceFree d (Some k) (cases arms).
Proof.
  induction arms; cbn [armUses cases]; rewrite ?free_app; intros F.
  - split; [constructor|discriminate].
  - destruct F as [L [B T]]. destruct (IHarms T) as [A Z]. split; cbn.
    + constructor; [split; [now apply free_labels|now apply (free_stmt_scope d _ k)]|exact A].
    + exact Z.
  - destruct F as [B T]. destruct (IHarms T) as [A Z]. split; cbn; [exact A|].
    intros s E. injection E as <-. now apply (free_stmt_scope d _ k).
Qed.

Lemma then_equal (x y u v : Command) : (forall e, x e = y e) -> (forall e, u e = v e) ->
  forall e, followedBy x u e = followedBy y v e.
Proof.
  intros X U e. unfold followedBy. rewrite X. destruct (y e) as [[out ws]| | | |]; cbn [next]; try reflexivity.
  destruct out; cbn [fst snd]; [reflexivity|now rewrite U].
Qed.
Lemma loop_equal (p q : Probe) (x y : Command) n :
  (forall j e, p j e = q j e) -> (forall e, x e = y e) ->
  forall j e, iterate p x n j e = iterate q y n j e.
Proof.
  intros P X. induction n; intros j e; cbn [iterate]; rewrite P;
    destruct (q j e) as [[mid|]| | | |]; cbn [next]; try reflexivity.
  apply then_equal; auto.
Qed.

Section ExecuteOwner.
Context (d : TypedDesign) (a b : InstanceId) (r t : Runner)
  (R : forall fn f e, table_lookup function_id_eq_dec fn (function_table d) = Some f -> r f e = t f e)
  (x y : Executor) (M : forall s, StmtFree d s -> forall e, x s e = y s e).
Local Ltac expr := match goal with H : FreeUses d (refs ?k ?z) |- _ =>
  rewrite (free_expr d a b r t R _ z k H) end.
Lemma seq_owner xs k : FreeUses d (seqUses k xs) -> forall e, runSeq x xs e = runSeq y xs e.
Proof.
  induction xs; cbn [seqUses runSeq]; rewrite ?free_app; intros F e; [reflexivity|].
  destruct F as [A B]. apply then_equal; [apply M; now apply (free_stmt_scope d _ k)|auto].
Qed.
Lemma branch_owner env sel q cs k : ChoiceFree d k cs ->
  branch d a r x sel q cs env = branch d b t y sel q cs env.
Proof.
  intros [F B]. unfold branch. assert (T : Forall (fun p => TestFree d k (fst p)) (fst cs)).
  { eapply Forall_impl; [|exact F]. intros p H. exact (proj1 H). }
  rewrite (free_choose d a b r t R _ _ _ _ _ _ _ T).
  destruct (choose d b t env sel q (fst cs) (snd cs) None) as [[s|]| | | |] eqn:C;
    cbn [next]; try reflexivity. apply M.
  assert (IN : In s (map snd (fst cs)) \/ snd cs = Some s).
  { assert (K : forall ls found fallback, choose d b t env sel q ls fallback found = Done (Some s) ->
          In s (map snd ls) \/ found = Some s \/ fallback = Some s).
        { induction ls as [|[u v] rest I]; intros found fallback D; cbn [choose] in D.
          - destruct found; [injection D as <-; auto|]. destruct fallback; [injection D as <-; auto|]. destruct (totalChoice q); discriminate.
          - apply next_done in D. destruct D as [h [H D]]. destruct h; [destruct (exclusive q); [destruct found; [discriminate|]|injection D as <-; left; now left]|];
              specialize (I _ _ D); cbn; intuition congruence. }
    specialize (K _ _ _ C). destruct K as [K|[K|K]]; auto; discriminate. }
  destruct IN as [IN|IN]; [|now apply B]. apply in_map_iff in IN.
  destruct IN as [p [E IN]]. rewrite Forall_forall in F. specialize (F _ IN). now rewrite <- E.
Qed.
Lemma execute_owner n s k : FreeUses d (stmtUses k s) -> forall e,
  execute d a r x n s e = execute d b t y n s e.
Proof.
  destruct s; cbn [stmtUses optionalRefs]; rewrite ?free_app; intros F e; cbn [execute].
  - reflexivity.
  - inversion F; subst. now apply (seq_owner _ scope).
  - unfold declareLocal. destruct (table_lookup _ _ _); cbn [require next]; try reflexivity.
     destruct (symbol_lifetime s),initializer; cbn [next optionalRefs] in *; try reflexivity. expr. reflexivity.
  - destruct (rhsFormb assignment); [|reflexivity]. unfold issueWrite.
    rewrite (free_capture d a b r t R e (SAssign assignment) k ltac:(cbn [stmtUses]; now apply free_app)). reflexivity.
  - unfold issueWrite. rewrite (free_capture d a b r t R e (SIncDec ann target op form conversion) k F). reflexivity.
  - destruct F as [A [B C]]. apply (branch_owner _ _ _ _ (Some k)), branches_free; try assumption.
    destruct else_branch; [exact C|exact I].
  - destruct F as [A B]. expr.
    destruct (runExpr d b t e selector) as [[v|vs]| | | |]; cbn [next packedValue]; try reflexivity.
    apply (branch_owner _ _ _ _ (Some k)),cases_free. exact B.
  - inversion F; subst. match goal with H : Forall _ (_ ++ _) |- _ => apply free_app in H; destruct H as [A B] end.
    apply free_app in B. destruct B as [B C]. apply free_app in C. destruct C as [C D].
    apply then_equal; [now apply (seq_owner _ scope)|]. apply loop_equal.
    + intros j env. destruct cond; cbn [forTest optionalRefs] in *; try reflexivity. expr. reflexivity.
    + apply then_equal; [apply M; now apply (free_stmt_scope d _ scope)|now apply (seq_owner _ scope)].
  - inversion F; subst. match goal with H : Forall _ (_ ++ _) |- _ => apply free_app in H; destruct H as [A B] end.
    apply loop_equal; [reflexivity|]. apply M. now apply (free_stmt_scope d _ scope).
  - destruct F as [A B]. expr. destruct (runExpr d b t e count); cbn [next]; try reflexivity.
    destruct (asIndex _ _ _); cbn [next]; try reflexivity. apply loop_equal; [reflexivity|].
    apply M. now apply (free_stmt_scope d _ k).
  - destruct value; cbn in F; [expr|]; reflexivity.
Qed.
End ExecuteOwner.

Lemma statement_owner d : WF d -> forall h a b s,
  StmtFree d s -> forall e, runStmt d a h s e = runStmt d b h s e.
Proof.
  intros W h. induction h as [|n IH]; intros a b s F e; [reflexivity|].
  cbn [runStmt]. refine (execute_owner d a b _ _ _ _ _ _ n s (ScId 0%N) (F _) e).
  - intros fn f env L. unfold statementBody.
    rewrite (IH a b (function_body f)). reflexivity.
    apply (free_stmt_scope d _ (lexical_scope f)). exact (function_free d W fn f L).
  - intros z Z env. now apply IH.
Qed.

Lemma empty_read d a b env i l : Completes (runRead d a emptyEnv i l) (runRead d b env i l).
Proof.
  unfold runRead. apply completes_next; [apply completes_refl|]. intro s.
  destruct (static_value s); [apply completes_refl|].
  intros v H. apply next_done in H. destruct H as [slot [S H]].
  apply next_done in H. destruct H as [u [U H]].
  destruct slot; cbn [lookup emptyEnv enter emptyTree own locals] in U;
    rewrite PositiveMap.gempty in U; discriminate.
Qed.

Lemma empty_expr d : WF d -> forall h a b env x,
  Completes (runExpr d a (statementBody (runStmt d a h)) emptyEnv x)
    (runExpr d b (statementBody (runStmt d b h)) env x).
Proof.
  intros W h a b env x.
  assert (I : forall fn vs, invoke d (statementBody (runStmt d a h)) fn vs =
    invoke d (statementBody (runStmt d b h)) fn vs).
  { intros fn vs. apply free_invoke. intros id f e F. unfold statementBody.
    rewrite (statement_owner d W h a b (function_body f)); [reflexivity|].
    apply (free_stmt_scope d _ (lexical_scope f)). exact (function_free d W id f F). }
  induction x using Expr_mut with
    (P0 := fun xs => Completes (runArgs d a (statementBody (runStmt d a h)) emptyEnv xs)
      (runArgs d b (statementBody (runStmt d b h)) env xs))
    (P1 := fun s => Completes (runWindow d a (statementBody (runStmt d a h)) emptyEnv s)
      (runWindow d b (statementBody (runStmt d b h)) env s));
    cbn [runExpr runArgs runWindow].
  all: repeat first [assumption | apply completes_refl | apply empty_read |
    rewrite I; apply completes_refl | apply completes_next; [|intro] |
    match goal with
    | |- Completes (match short ?op ?v with _ => _ end) _ => destruct (short op v)
    | |- Completes (if nonzero ?v then _ else _) _ => destruct (nonzero v)
    end].
Qed.

Lemma window_height d owner n m env s : (n <= m)%nat ->
  Refines (runWindow d owner (statementBody (runStmt d owner n)) env s)
    (runWindow d owner (statementBody (runStmt d owner m)) env s).
Proof.
  intro L. assert (R : forall f e, Refines (statementBody (runStmt d owner n) f e)
    (statementBody (runStmt d owner m) f e)).
  { intros f e. unfold statementBody. apply refines_next; [exact (execution_stable d owner n m (function_body f) e L)|intro; apply refines_refl]. }
  destruct s; cbn [runWindow]; fold (runExpr d owner (statementBody (runStmt d owner n)) env)
    (runExpr d owner (statementBody (runStmt d owner m)) env);
    repeat first [apply refines_refl | apply refines_expr; exact R | apply refines_next; [|intro]].
Qed.

Theorem static_window_unique d owner h env s w w' :
  WF d ->
  runWindow d (ne_head (design_roots d))
    (statementBody (runStmt d (ne_head (design_roots d)) (List.length (function_table d) + 32)%nat)) emptyEnv s = Done w ->
  runWindow d owner (statementBody (runStmt d owner h)) env s = Done w' -> w = w'.
Proof.
  intros W A B.
  set (n := (List.length (function_table d) + 32)%nat) in *.
  assert (A' : runWindow d (ne_head (design_roots d))
    (statementBody (runStmt d (ne_head (design_roots d)) (n+h)%nat)) emptyEnv s = Done w).
  { rewrite <- (window_height d (ne_head (design_roots d)) n (n+h)%nat emptyEnv s ltac:(lia)) by congruence. exact A. }
  assert (B' : runWindow d owner (statementBody (runStmt d owner (n+h)%nat)) env s = Done w').
  { rewrite <- (window_height d owner h (n+h)%nat env s ltac:(lia)) by congruence. exact B. }
  assert (C : Completes
    (runWindow d (ne_head (design_roots d)) (statementBody (runStmt d (ne_head (design_roots d)) (n+h)%nat)) emptyEnv s)
    (runWindow d owner (statementBody (runStmt d owner (n+h)%nat)) env s)).
  { destruct s; cbn [runWindow]; fold
      (runExpr d (ne_head (design_roots d)) (statementBody (runStmt d (ne_head (design_roots d)) (n+h)%nat)) emptyEnv)
      (runExpr d owner (statementBody (runStmt d owner (n+h)%nat)) env);
      repeat first [apply completes_refl | apply empty_expr; exact W | apply completes_next; [|intro]]. }
  specialize (C _ A'). congruence.
Qed.
