From Stdlib Require Import Lia FMapPositive.
Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Check.Access.
From Cyclith.Activation.Exec Require Import SzBits Value HMap Operands Operators Region Prepare Invoke.
From Cyclith.Activation.Spec Require Import Storage Operands Operators Control.
From Cyclith.Activation.Masked Require Import Storage StorageLaws Eval Address Assignment Control Statement HeightLaws Laws.
Require Import Cyclith.Activation.Proofs.RegionLaws.
Require Import Cyclith.Activation.Proofs.Operands.
Require Import Cyclith.Activation.Proofs.StorageLaws.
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
Lemma free_eval env x k : FreeUses d (refs k x) ->
  evalPartial d a r env x = evalPartial d b t env x.
Proof.
  induction x using Expr_mut with
    (P0 := fun xs => FreeUses d (argRefs k xs) -> runArgs d a r env xs = runArgs d b t env xs)
    (P1 := fun s => FreeUses d (indexRefs k s) -> runWindow d a r env s = runWindow d b t env s);
    cbn [refs argRefs indexRefs evalPartial runArgs runWindow];
    fold (evalPartial d a r env) (evalPartial d b t env)
      (runArgs d a r env) (runArgs d b t env)
      (runWindow d a r env) (runWindow d b t env);
    rewrite ?free_app; intros H; try reflexivity.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: try match goal with I : FreeUses _ _ -> _ = _ |- _ => rewrite (I ltac:(assumption)) end.
  all: try match goal with I : FreeUses _ _ -> _ = _ |- _ => rewrite (I ltac:(assumption)) end.
  all: try match goal with I : FreeUses _ _ -> _ = _ |- _ => rewrite (I ltac:(assumption)) end.
  all: try reflexivity.
  - inversion H; subst.
    destruct (shapeOf d (exprType (ERead ann symbol))) as [l|]; [|reflexivity].
    cbn [require next].
    destruct (table_lookup symbol_id_eq_dec symbol (symbol_table d)) as [s|] eqn:S; [|reflexivity].
    cbn [require next]. destruct (static_value s) eqn:C; [reflexivity|].
    assert (OF : forall j, symbol_owner s <> InstanceOwner j) by exact (H2 _ S C).
    unfold slotOf. destruct (symbol_owner s) eqn:O;
      try (exfalso; apply (OF instance); reflexivity); reflexivity.
  - inversion H; subst.
    match goal with I : FreeUses _ _ -> _ = _ |- _ => rewrite (I ltac:(assumption)) end.
    match goal with |- context [require ?q] => destruct q as [l|] end; [|reflexivity].
    cbn [require next].
    match goal with |- context [runArgs d b t env ?xs] => destruct (runArgs d b t env xs) end;
      cbn [next]; try reflexivity.
    rewrite free_invoke. reflexivity.
Qed.
End OwnerChange.

Section FreeExecution.
Context (d : TypedDesign) (a b : InstanceId) (r t : Runner)
  (R : forall fn f e, table_lookup function_id_eq_dec fn (function_table d) = Some f -> r f e = t f e).
Local Ltac expr := match goal with H : FreeUses d (refs ?k ?x) |- _ =>
  unfold evalDemand; rewrite (free_eval d a b r t R _ x k H) end.
Lemma free_demand env x k : FreeUses d (refs k x) ->
  evalDemand d a r env x = evalDemand d b t env x.
Proof. intro H. expr. reflexivity. Qed.
Lemma free_window env s k : FreeUses d (indexRefs k s) ->
  runWindow d a r env s = runWindow d b t env s.
Proof.
  destruct s; cbn [indexRefs runWindow];
    fold (evalPartial d a r env) (evalPartial d b t env); intro H;
    try rewrite (free_eval d a b r t R env _ k H); reflexivity.
Qed.
Lemma free_target env x k : FreeUses d (refs k (targetView x)) ->
  resolvePartialTarget d a r env x = resolvePartialTarget d b t env x.
Proof.
  induction x using LValue_mut with (P0 := fun xs => FreeUses d (argRefs k (targetViews xs)) ->
    resolvePartialTargets d a r env xs = resolvePartialTargets d b t env xs);
    cbn [targetView targetViews refs argRefs resolvePartialTarget resolvePartialTargets];
    fold (resolvePartialTarget d a r env) (resolvePartialTarget d b t env)
      (resolvePartialTargets d a r env) (resolvePartialTargets d b t env);
    rewrite ?free_app; intro H; try reflexivity.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: try match goal with I : FreeUses _ _ -> _ = _ |- _ => rewrite (I ltac:(assumption)) end.
  all: try match goal with I : FreeUses _ _ -> _ = _ |- _ => rewrite (I ltac:(assumption)) end.
  all: try reflexivity.
  - inversion H; subst. match goal with |- context [require ?q] => destruct q end; cbn [require next]; try reflexivity.
    match goal with F : OwnerFree d (Ref _ ?i) |- _ => rewrite (free_destination d a b i F) end. reflexivity.
  - match goal with |- context [require ?q] => destruct q end; cbn [require next]; try reflexivity.
    match goal with |- context [resolvePartialTarget d b t env ?y] => destruct (resolvePartialTarget d b t env y) end;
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
  capturePartialWrite d a r env s = capturePartialWrite d b t env s.
Proof.
  destruct s; cbn [stmtUses capturePartialWrite]; rewrite ?free_app; intro H; try reflexivity.
  - destruct H as [A B]. rewrite (free_target _ _ _ A).
    destruct (resolvePartialTarget d b t env (assignment_target assignment)); cbn [next]; try reflexivity.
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
  choosePartial d a r env sel q xs fallback found =
  choosePartial d b t env sel q xs fallback found.
Proof.
  intro H. revert found. induction H as [|[test s] tail H T IH]; intro found; cbn [choosePartial]; [reflexivity|].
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
  - inversion H; subst. constructor; auto. apply IHx. exact H3.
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
  rewrite (free_demand d a b r t R _ z k H) end.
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
  destruct (choosePartial d b t env sel q (fst cs) (snd cs) None) as [[s|]| | | |] eqn:C;
    cbn [next]; try reflexivity. apply M.
  assert (IN : In s (map snd (fst cs)) \/ snd cs = Some s).
  { assert (K : forall ls found fallback, choosePartial d b t env sel q ls fallback found = Done (Some s) ->
          In s (map snd ls) \/ found = Some s \/ fallback = Some s).
        { induction ls as [|[u v] rest I]; intros found fallback D; cbn [choosePartial] in D.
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
    destruct (evalDemand d b t e selector) as [[v|vs]| | | |]; cbn [next packedValue]; try reflexivity.
    apply (branch_owner _ _ _ _ (Some k)),cases_free. exact B.
  - inversion F; subst. match goal with H : Forall _ (_ ++ _) |- _ => apply free_app in H; destruct H as [A B] end.
    apply free_app in B. destruct B as [B C]. apply free_app in C. destruct C as [C D].
    apply then_equal; [now apply (seq_owner _ scope)|]. apply loop_equal.
    + intros j env. destruct cond; cbn [forTest optionalRefs] in *; try reflexivity. expr. reflexivity.
    + apply then_equal; [apply M; now apply (free_stmt_scope d _ scope)|now apply (seq_owner _ scope)].
  - inversion F; subst. match goal with H : Forall _ (_ ++ _) |- _ => apply free_app in H; destruct H as [A B] end.
    apply loop_equal; [reflexivity|]. apply M. now apply (free_stmt_scope d _ scope).
  - destruct F as [A B]. expr. destruct (evalDemand d b t e count); cbn [next]; try reflexivity.
    destruct (asIndex _ _ _); cbn [next]; try reflexivity. apply loop_equal; [reflexivity|].
    apply M. now apply (free_stmt_scope d _ k).
  - destruct value; cbn in F; [expr|]; reflexivity.
Qed.
End ExecuteOwner.

Lemma masked_statement_owner d : WF d -> forall h a b s,
  StmtFree d s -> forall e, runStmtPartial d a h s e = runStmtPartial d b h s e.
Proof.
  intros W h. induction h as [|n IH]; intros a b s F e; [reflexivity|].
  cbn [runStmtPartial]. refine (execute_owner d a b _ _ _ _ _ _ n s (ScId 0%N) (F _) e).
  - intros fn f env L. unfold statementBody.
    rewrite (IH a b (function_body f)). reflexivity.
    apply (free_stmt_scope d _ (lexical_scope f)). exact (function_free d W fn f L).
  - intros z Z env. now apply IH.
Qed.

(* Bitwise mask inclusion helper *)
Definition MaskIncluded (m m' : KnownMask) : Prop :=
  forall i, N.testbit m i = true -> N.testbit m' i = true.

Lemma mask_included_refl m : MaskIncluded m m.
Proof. intros i H. exact H. Qed.

Lemma mask_included_full_eq m v :
  N.land m (fullMask v) = fullMask v -> MaskIncluded (fullMask v) m.
Proof.
  intros H i T. pose proof (f_equal (fun x => N.testbit x i) H) as E.
  cbn beta in E. rewrite N.land_spec, T, Bool.andb_true_r in E. exact E.
Qed.

Lemma mask_included_fully_known pv pv' :
  partialPayload pv' = partialPayload pv ->
  MaskIncluded (knownMask pv) (knownMask pv') ->
  fullyKnown pv = true -> fullyKnown pv' = true.
Proof.
  intros Payload Inc FK. unfold fullyKnown in *. rewrite Payload.
  apply N.eqb_eq in FK. apply N.eqb_eq.
  apply N.bits_inj; intro i. rewrite N.land_spec.
  destruct (N.testbit (fullMask (partialPayload pv)) i) eqn:B.
  - rewrite Bool.andb_true_r. apply Inc.
    pose proof (f_equal (fun x => N.testbit x i) FK) as E.
    cbn beta in E. rewrite N.land_spec, B, Bool.andb_true_r in E. exact E.
  - apply Bool.andb_false_r.
Qed.

Lemma mask_included_demand pv pv' v :
  partialPayload pv' = partialPayload pv ->
  MaskIncluded (knownMask pv) (knownMask pv') ->
  demand pv = Done v -> demand pv' = Done v.
Proof.
  intros Payload Inc D. apply demand_sound in D. destruct D as [FK ->].
  unfold demand. rewrite (mask_included_fully_known pv pv' Payload Inc FK), Payload. reflexivity.
Qed.

Lemma mask_included_project pv pv' u p :
  partialPayload pv' = partialPayload pv ->
  MaskIncluded (knownMask pv) (knownMask pv') ->
  partialProject pv u = Done p ->
  exists p', partialProject pv' u = Done p' /\
    partialPayload p' = partialPayload p /\
    MaskIncluded (knownMask p) (knownMask p').
Proof.
  intros Payload Inc H. unfold partialProject in *. rewrite Payload.
  apply next_done in H. destruct H as [v [Proj [= <-]]].
  rewrite Proj. eexists. split; [reflexivity|]. split; [reflexivity|].
  intros i T. cbn [knownMask] in *.
  rewrite N.land_spec in T |- *. apply Bool.andb_true_iff in T. destruct T as [T1 T2].
  apply Bool.andb_true_iff. split; [|exact T2].
  rewrite N.shiftr_spec' in T1 |- *. apply Inc. exact T1.
Qed.

Lemma masked_empty_eval d : WF d -> forall h a b env x pv,
  evalPartial d a (statementBody (runStmtPartial d a h)) (fullEnv emptyEnv) x = Done pv ->
  exists pv', evalPartial d b (statementBody (runStmtPartial d b h)) env x = Done pv' /\
    partialPayload pv' = partialPayload pv /\
    MaskIncluded (knownMask pv) (knownMask pv').
Proof.
  intros W h a b env x.
  assert (I : forall fn vs, invoke d (statementBody (runStmtPartial d a h)) fn vs =
    invoke d (statementBody (runStmtPartial d b h)) fn vs).
  { intros fn vs. apply free_invoke. intros id f e F. unfold statementBody.
    rewrite (masked_statement_owner d W h a b (function_body f)); [reflexivity|].
    apply (free_stmt_scope d _ (lexical_scope f)). exact (function_free d W id f F). }
  induction x using Expr_mut with
    (P0 := fun xs => Completes (runArgs d a (statementBody (runStmtPartial d a h)) (fullEnv emptyEnv) xs)
      (runArgs d b (statementBody (runStmtPartial d b h)) env xs))
    (P1 := fun s => Completes (runWindow d a (statementBody (runStmtPartial d a h)) (fullEnv emptyEnv) s)
      (runWindow d b (statementBody (runStmtPartial d b h)) env s));
    cbn [evalPartial runArgs runWindow];
    fold (evalPartial d a (statementBody (runStmtPartial d a h)) (fullEnv emptyEnv))
         (evalPartial d b (statementBody (runStmtPartial d b h)) env)
         (runArgs d a (statementBody (runStmtPartial d a h)) (fullEnv emptyEnv))
         (runArgs d b (statementBody (runStmtPartial d b h)) env)
         (runWindow d a (statementBody (runStmtPartial d a h)) (fullEnv emptyEnv))
         (runWindow d b (statementBody (runStmtPartial d b h)) env).
  - intros pv H. eexists; split; [exact H|split; [reflexivity|apply mask_included_refl]].
  - intros pv H. apply next_done in H. destruct H as [l [L H]]. rewrite L.
    apply next_done in H. destruct H as [v [V H]].
    apply next_done in V. destruct V as [s [S V]]. rewrite S. cbn [next].
    destruct (static_value s) eqn:C.
    + rewrite V. eexists; split; [exact H|split; [reflexivity|apply mask_included_refl]].
    + apply next_done in V. destruct V as [k [K V]].
      rewrite partialLookup_full in V.
      destruct k; cbn [lookup emptyEnv enter emptyTree own locals] in V;
        rewrite PositiveMap.gempty in V; discriminate.
  - intros pv H. apply next_done in H. destruct H as [l [L H]]. rewrite L.
    apply next_done in H. destruct H as [v [V H]].
    apply next_done in V. destruct V as [pa [PA V]].
    apply next_done in V. destruct V as [u [U V]].
    destruct (IHx _ PA) as [pa' [PA' [Pay Inc]]].
    rewrite PA'. cbn [next]. rewrite (mask_included_demand _ _ _ Pay Inc U).
    cbn [next]. rewrite V. eexists; split; [exact H|split; [reflexivity|apply mask_included_refl]].
  - intros pv H. apply next_done in H. destruct H as [l [L H]]. rewrite L.
    apply next_done in H. destruct H as [v [V H]].
    apply next_done in V. destruct V as [pa [PA V]].
    apply next_done in V. destruct V as [u [U V]].
    destruct (IHx _ PA) as [pa' [PA' [Pay Inc]]].
    rewrite PA'. cbn [next]. rewrite (mask_included_demand _ _ _ Pay Inc U).
    cbn [next]. rewrite V. eexists; split; [exact H|split; [reflexivity|apply mask_included_refl]].
  - intros pv H. apply next_done in H. destruct H as [l [L H]]. rewrite L.
    apply next_done in H. destruct H as [v [V H]].
    apply next_done in V. destruct V as [pu [PU V]].
    apply next_done in V. destruct V as [u [U V]].
    apply next_done in V. destruct V as [a0 [A0 V]].
    destruct (IHx1 _ PU) as [pu' [PU' [Pay1 Inc1]]].
    rewrite PU'. cbn [next]. rewrite (mask_included_demand _ _ _ Pay1 Inc1 U).
    cbn [next]. rewrite A0. cbn [next].
    destruct (short op a0).
    + rewrite V. eexists; split; [exact H|split; [reflexivity|apply mask_included_refl]].
    + apply next_done in V. destruct V as [p [P V]]. rewrite P. cbn [next].
      apply next_done in V. destruct V as [pt [PT V]].
      apply next_done in V. destruct V as [t [T V]].
      destruct (IHx2 _ PT) as [pt' [PT' [Pay2 Inc2]]].
      rewrite PT'. cbn [next]. rewrite (mask_included_demand _ _ _ Pay2 Inc2 T).
      cbn [next]. rewrite V. eexists; split; [exact H|split; [reflexivity|apply mask_included_refl]].
  - intros pv H. apply next_done in H. destruct H as [l [L H]]. rewrite L.
    apply next_done in H. destruct H as [v [V H]].
    apply next_done in V. destruct V as [pu [PU V]].
    apply next_done in V. destruct V as [u [U V]].
    apply next_done in V. destruct V as [a0 [A0 V]].
    destruct (IHx1 _ PU) as [pu' [PU' [Pay1 Inc1]]].
    rewrite PU'. cbn [next]. rewrite (mask_included_demand _ _ _ Pay1 Inc1 U).
    cbn [next]. rewrite A0. cbn [next].
    destruct (nonzero a0).
    + destruct (IHx2 _ V) as [v' [V' [Pay Inc]]].
      rewrite V'. cbn [next]. apply next_done in H. destruct H as [cx [CX [= <-]]].
      rewrite Pay, CX. eexists; split; [reflexivity|split; [reflexivity|exact Inc]].
    + destruct (IHx3 _ V) as [v' [V' [Pay Inc]]].
      rewrite V'. cbn [next]. apply next_done in H. destruct H as [cx [CX [= <-]]].
      rewrite Pay, CX. eexists; split; [reflexivity|split; [reflexivity|exact Inc]].
  - intros pv H. apply next_done in H. destruct H as [l [L H]]. rewrite L.
    apply next_done in H. destruct H as [v [V H]].
    apply next_done in V. destruct V as [vs [VS V]].
    rewrite (IHx _ VS). cbn [next]. rewrite V.
    eexists; split; [exact H|split; [reflexivity|apply mask_included_refl]].
  - intros pv H. apply next_done in H. destruct H as [l [L H]]. rewrite L.
    apply next_done in H. destruct H as [v [V H]].
    apply next_done in V. destruct V as [pa [PA V]].
    apply next_done in V. destruct V as [u [U V]].
    destruct (IHx _ PA) as [pa' [PA' [Pay Inc]]].
    rewrite PA'. cbn [next]. rewrite (mask_included_demand _ _ _ Pay Inc U).
    cbn [next]. rewrite V. eexists; split; [exact H|split; [reflexivity|apply mask_included_refl]].
  - intros pv H. apply next_done in H. destruct H as [l [L H]]. rewrite L.
    apply next_done in H. destruct H as [v [V H]].
    apply next_done in V. destruct V as [raw [RAW V]].
    apply next_done in V. destruct V as [p [P V]].
    apply next_done in V. destruct V as [w [W0 V]].
    apply next_done in V. destruct V as [u [U V]].
    destruct (IHx _ RAW) as [raw' [RAW' [Pay Inc]]].
    rewrite RAW'. cbn [next].
    assert (SB : exists p', selectBase (storageRooted x) raw' = Done p' /\
      partialPayload p' = partialPayload p /\ MaskIncluded (knownMask p) (knownMask p')).
    { destruct (storageRooted x); cbn [selectBase] in P |- *.
      - inversion P; subst. eexists; split; [reflexivity|split; assumption].
      - apply next_done in P. destruct P as [dv [DV [= <-]]].
        rewrite (mask_included_demand _ _ _ Pay Inc DV).
        eexists; split; [reflexivity|split; [reflexivity|apply mask_included_refl]]. }
    destruct SB as [p' [P' [PayP IncP]]].
    rewrite P'. cbn [next]. rewrite (IHx0 _ W0). cbn [next]. rewrite U. cbn [next].
    destruct (mask_included_project _ _ _ _ PayP IncP V) as [v' [V' [PayV IncV]]].
    rewrite V'. cbn [next]. apply next_done in H. destruct H as [cx [CX [= <-]]].
    rewrite PayV, CX. eexists; split; [reflexivity|split; [reflexivity|exact IncV]].
  - intros pv H. apply next_done in H. destruct H as [l [L H]]. rewrite L.
    apply next_done in H. destruct H as [v [V H]].
    apply next_done in V. destruct V as [raw [RAW V]].
    apply next_done in V. destruct V as [p [P V]].
    apply next_done in V. destruct V as [u [U V]].
    destruct (IHx _ RAW) as [raw' [RAW' [Pay Inc]]].
    rewrite RAW'. cbn [next].
    assert (SB : exists p', selectBase (storageRooted x) raw' = Done p' /\
      partialPayload p' = partialPayload p /\ MaskIncluded (knownMask p) (knownMask p')).
    { destruct (storageRooted x); cbn [selectBase] in P |- *.
      - inversion P; subst. eexists; split; [reflexivity|split; assumption].
      - apply next_done in P. destruct P as [dv [DV [= <-]]].
        rewrite (mask_included_demand _ _ _ Pay Inc DV).
        eexists; split; [reflexivity|split; [reflexivity|apply mask_included_refl]]. }
    destruct SB as [p' [P' [PayP IncP]]].
    rewrite P'. cbn [next]. rewrite U. cbn [next].
    destruct (mask_included_project _ _ _ _ PayP IncP V) as [v' [V' [PayV IncV]]].
    rewrite V'. cbn [next]. apply next_done in H. destruct H as [cx [CX [= <-]]].
    rewrite PayV, CX. eexists; split; [reflexivity|split; [reflexivity|exact IncV]].
  - intros pv H. apply next_done in H. destruct H as [l [L H]]. rewrite L.
    apply next_done in H. destruct H as [v [V H]].
    apply next_done in V. destruct V as [vs [VS V]].
    rewrite (IHx _ VS). cbn [next]. rewrite <- I. rewrite V.
    eexists; split; [exact H|split; [reflexivity|apply mask_included_refl]].
  - intros pv H. apply next_done in H. destruct H as [l [L H]]. rewrite L.
    apply next_done in H. destruct H as [v [V H]].
    apply next_done in V. destruct V as [pa [PA V]].
    apply next_done in V. destruct V as [u [U V]].
    destruct (IHx _ PA) as [pa' [PA' [Pay Inc]]].
    rewrite PA'. cbn [next]. rewrite (mask_included_demand _ _ _ Pay Inc U).
    cbn [next]. rewrite V. eexists; split; [exact H|split; [reflexivity|apply mask_included_refl]].
  - intros pv H. apply next_done in H. destruct H as [l [L H]]. rewrite L.
    apply next_done in H. destruct H as [v [V H]].
    apply next_done in V. destruct V as [vs [VS V]].
    rewrite (IHx _ VS). cbn [next]. rewrite V.
    eexists; split; [exact H|split; [reflexivity|apply mask_included_refl]].
  - apply completes_refl.
  - intros vs H. apply next_done in H. destruct H as [pa [PA H]].
    apply next_done in H. destruct H as [u [U H]].
    destruct (IHx _ PA) as [pa' [PA' [Pay Inc]]].
    rewrite PA'. cbn [next]. rewrite (mask_included_demand _ _ _ Pay Inc U).
    cbn [next]. exact (completes_next _ _ _ _ IHx0 (fun _ => completes_refl _) _ H).
  - intros w H. apply next_done in H. destruct H as [pa [PA H]].
    apply next_done in H. destruct H as [u [U H]].
    destruct (IHx _ PA) as [pa' [PA' [Pay Inc]]].
    rewrite PA'. cbn [next]. rewrite (mask_included_demand _ _ _ Pay Inc U).
    cbn [next]. exact H.
  - apply completes_refl.
  - intros w H. apply next_done in H. destruct H as [pa [PA H]].
    apply next_done in H. destruct H as [u [U H]].
    destruct (IHx _ PA) as [pa' [PA' [Pay Inc]]].
    rewrite PA'. cbn [next]. rewrite (mask_included_demand _ _ _ Pay Inc U).
    cbn [next]. exact H.
  - intros w H. apply next_done in H. destruct H as [pa [PA H]].
    apply next_done in H. destruct H as [u [U H]].
    destruct (IHx _ PA) as [pa' [PA' [Pay Inc]]].
    rewrite PA'. cbn [next]. rewrite (mask_included_demand _ _ _ Pay Inc U).
    cbn [next]. exact H.
Qed.

Lemma masked_empty_expr d : WF d -> forall h a b env x,
  Completes (evalDemand d a (statementBody (runStmtPartial d a h)) (fullEnv emptyEnv) x)
    (evalDemand d b (statementBody (runStmtPartial d b h)) env x).
Proof.
  intros W h a b env x v H. unfold evalDemand in H |- *.
  apply next_done in H. destruct H as [pv [E D]].
  destruct (masked_empty_eval d W h a b env x pv E) as [pv' [E' [Pay Inc]]].
  rewrite E'. cbn [next]. eapply mask_included_demand; eassumption.
Qed.

Lemma masked_window_height d owner n m env s : (n <= m)%nat ->
  Refines (runWindow d owner (statementBody (runStmtPartial d owner n)) env s)
    (runWindow d owner (statementBody (runStmtPartial d owner m)) env s).
Proof.
  intro L. apply flatHeight_window. now apply flatHeight_runner.
Qed.

(* Pure Env ContextExtends (retained for planner context arithmetic). *)
Definition ContextExtends (context actual : Env) := forall k v,
  lookup context k = Some v -> lookup actual k = Some v.

Lemma context_extends_refl env : ContextExtends env env.
Proof. intros k v H. exact H. Qed.

Lemma context_extends_trans a b c : ContextExtends a b -> ContextExtends b c ->
  ContextExtends a c.
Proof. intros A B k v H. apply B, A, H. Qed.

Lemma context_extends_empty env : ContextExtends emptyEnv env.
Proof.
  intros [i|i] v H; cbn [lookup emptyEnv enter emptyTree own locals] in H;
    rewrite PositiveMap.gempty in H; discriminate.
Qed.

Lemma context_extends_bind context actual k v : ContextExtends context actual ->
  ContextExtends (bind context k v) (bind actual k v).
Proof.
  intros E j u H.
  assert (D : {k=j}+{k<>j}) by (decide equality; apply symbol_id_eq_dec).
  destruct D as [->|D].
  - rewrite lookup_bind in H |- *. exact H.
  - rewrite lookup_other in H |- * by exact D. eapply E; exact H.
Qed.

Lemma context_extends_forget context actual i : ContextExtends context actual ->
  ContextExtends (forgetLocal context i) (forgetLocal actual i).
Proof.
  intros E [j|j] v H; cbn [forgetLocal lookup own locals] in *.
  - exact (E (InstanceSlot j) v H).
  - destruct (Pos.eq_dec (symbolKey i) (symbolKey j)) as [K|K].
    + rewrite K, PositiveMap.grs in H. discriminate.
    + rewrite PositiveMap.gro in H |- * by congruence.
      exact (E (LocalSlot j) v H).
Qed.

Lemma context_forget_weakens context i :
  ContextExtends (forgetContextSymbol context i) context.
Proof.
  intros [j|j] v H; cbn [forgetContextSymbol lookup own locals] in H.
  all: destruct (Pos.eq_dec (symbolKey i) (symbolKey j)) as [K|K].
  all: try (rewrite K, PositiveMap.grs in H; discriminate).
  all: rewrite PositiveMap.gro in H by congruence; exact H.
Qed.

Lemma context_extends_forget_symbol context actual i : ContextExtends context actual ->
  ContextExtends (forgetContextSymbol context i) (forgetContextSymbol actual i).
Proof.
  intros E [j|j] v H; cbn [forgetContextSymbol lookup own locals] in H |- *.
  all: destruct (Pos.eq_dec (symbolKey i) (symbolKey j)) as [K|K].
  all: try (rewrite K, PositiveMap.grs in H; discriminate).
  all: rewrite PositiveMap.gro in H |- * by congruence.
  - exact (E (InstanceSlot j) v H).
  - exact (E (LocalSlot j) v H).
Qed.

(* Certified planner context embedded into a masked PartialEnv. *)
Definition PartialContextExtends (context : Env) (actual : PartialEnv) : Prop :=
  forall k v, lookup context k = Some v ->
    lookup (partialData actual) k = Some v /\
    N.land (maskAt actual k) (fullMask v) = fullMask v.

Lemma partial_context_extends_empty actual : PartialContextExtends emptyEnv actual.
Proof.
  intros [i|i] v H; cbn [lookup emptyEnv enter emptyTree own locals] in H;
    rewrite PositiveMap.gempty in H; discriminate.
Qed.

Lemma partial_context_extends_trans_env a b pe :
  ContextExtends a b -> PartialContextExtends b pe -> PartialContextExtends a pe.
Proof. intros A B k v H. apply B, A, H. Qed.

Lemma partial_context_extends_fullEnv a b :
  ContextExtends a b -> PartialContextExtends a (fullEnv b).
Proof.
  intros E k v H. specialize (E k v H). split; [exact E|].
  rewrite (fullEnv_mask b k v E). apply N.land_diag.
Qed.

Lemma partial_context_extends_bindFull context actual k v :
  PartialContextExtends context actual ->
  PartialContextExtends (bind context k v) (bindFull actual k v).
Proof.
  intros E j u H.
  assert (D : {k=j}+{k<>j}) by (decide equality; apply symbol_id_eq_dec).
  destruct D as [->|D].
  - rewrite lookup_bind in H. injection H as <-.
    unfold bindFull. rewrite bindPartial_data, lookup_bind, maskAt_bind_same.
    split; [reflexivity|apply N.land_diag].
  - rewrite lookup_other in H by exact D.
    unfold bindFull. rewrite bindPartial_data, lookup_other by exact D.
    rewrite maskAt_bind_other by exact D. exact (E j u H).
Qed.

Lemma partial_context_extends_forgetLocal context actual i :
  PartialContextExtends context actual ->
  PartialContextExtends (forgetLocal context i) (forgetPartial actual i).
Proof.
  intros E [j|j] v H; cbn [forgetLocal forgetPartial partialData lookup own locals] in *.
  - exact (E (InstanceSlot j) v H).
  - destruct (Pos.eq_dec (symbolKey i) (symbolKey j)) as [K|K].
    + rewrite K, PositiveMap.grs in H. discriminate.
    + assert (NE : LocalSlot j <> LocalSlot i).
      { intro Eq; injection Eq as Eq; apply K; now rewrite Eq. }
      rewrite maskAt_forget_other by exact NE.
      rewrite PositiveMap.gro in H |- * by congruence.
      exact (E (LocalSlot j) v H).
Qed.

Lemma partial_context_extends_bindFull_forget context actual i v :
  PartialContextExtends context actual ->
  PartialContextExtends (bind context (LocalSlot i) v)
    (bindFull (forgetPartial actual i) (LocalSlot i) v).
Proof.
  intros E j u H.
  assert (D : {LocalSlot i = j} + {LocalSlot i <> j}) by (decide equality; apply symbol_id_eq_dec).
  destruct D as [<-|D].
  - rewrite lookup_bind in H. injection H as <-.
    unfold bindFull. rewrite bindPartial_data, lookup_bind, maskAt_bind_same.
    split; [reflexivity|apply N.land_diag].
  - rewrite lookup_other in H by exact D.
    unfold bindFull. rewrite bindPartial_data, lookup_other by exact D.
    rewrite maskAt_bind_other by exact D.
    destruct j as [s|s].
    + exact (E (InstanceSlot s) u H).
    + assert (K : symbolKey i <> symbolKey s).
      { intro Eq; apply symbolKey_inj in Eq; apply D; now f_equal. }
      rewrite maskAt_forget_other by (intro Eq; apply D; now symmetry).
      cbn [forgetPartial partialData forgetLocal lookup locals].
      rewrite PositiveMap.gro by congruence.
      exact (E (LocalSlot s) u H).
Qed.

Lemma partial_context_forget_weakens context actual i :
  PartialContextExtends context actual ->
  PartialContextExtends (forgetContextSymbol context i) actual.
Proof.
  intro E. eapply partial_context_extends_trans_env; [apply context_forget_weakens|exact E].
Qed.

Lemma partial_context_extends_fresh context actual :
  PartialContextExtends context actual ->
  PartialContextExtends (freshFrame context) (freshPartial actual).
Proof.
  intros E [j|j] v H.
  - exact (E (InstanceSlot j) v H).
  - change (PositiveMap.find (symbolKey j) (PositiveMap.empty Value) = Some v) in H.
    rewrite PositiveMap.gempty in H. discriminate.
Qed.

Lemma partial_context_lookup context actual k pv :
  PartialContextExtends context actual ->
  partialLookup (fullEnv context) k = Some pv ->
  exists pv', partialLookup actual k = Some pv' /\
    partialPayload pv' = partialPayload pv /\
    MaskIncluded (knownMask pv) (knownMask pv').
Proof.
  intros E H. rewrite partialLookup_full in H.
  destruct (lookup context k) as [v|] eqn:L; [|discriminate].
  injection H as <-. destruct (E k v L) as [L' M].
  unfold partialLookup. rewrite L'. cbn.
  eexists. split; [reflexivity|]. split; [reflexivity|].
  now apply mask_included_full_eq.
Qed.

Lemma partial_context_eval d owner run context actual x :
  PartialContextExtends context actual ->
  forall pv, evalPartial d owner run (fullEnv context) x = Done pv ->
  exists pv', evalPartial d owner run actual x = Done pv' /\
    partialPayload pv' = partialPayload pv /\
    MaskIncluded (knownMask pv) (knownMask pv').
Proof.
  intro E. induction x using Expr_mut with
    (P0 := fun xs => Completes (runArgs d owner run (fullEnv context) xs)
      (runArgs d owner run actual xs))
    (P1 := fun s => Completes (runWindow d owner run (fullEnv context) s)
      (runWindow d owner run actual s));
    cbn [evalPartial runArgs runWindow];
    fold (evalPartial d owner run (fullEnv context))
         (evalPartial d owner run actual)
         (runArgs d owner run (fullEnv context))
         (runArgs d owner run actual)
         (runWindow d owner run (fullEnv context))
         (runWindow d owner run actual).
  - intros pv H. eexists; split; [exact H|split; [reflexivity|apply mask_included_refl]].
  - intros pv H. apply next_done in H. destruct H as [l [L H]]. rewrite L.
    apply next_done in H. destruct H as [v [V H]].
    apply next_done in V. destruct V as [s [S V]]. rewrite S. cbn [next].
    destruct (static_value s) eqn:C.
    + rewrite V. eexists; split; [exact H|split; [reflexivity|apply mask_included_refl]].
    + apply next_done in V. destruct V as [k [K V]]. rewrite K. cbn [next].
      unfold fetch in V |- *.
      destruct (partialLookup (fullEnv context) k) as [rp|] eqn:PL; [|discriminate].
      injection V as <-.
      destruct (partial_context_lookup context actual k rp E PL) as [rp' [PL' [Pay Inc]]].
      rewrite PL'. cbn [next]. apply next_done in H. destruct H as [cx [CX [= <-]]].
      rewrite Pay, CX. eexists; split; [reflexivity|split; [reflexivity|exact Inc]].
  - intros pv H. apply next_done in H. destruct H as [l [L H]]. rewrite L.
    apply next_done in H. destruct H as [v [V H]].
    apply next_done in V. destruct V as [pa [PA V]].
    apply next_done in V. destruct V as [u [U V]].
    destruct (IHx _ PA) as [pa' [PA' [Pay Inc]]].
    rewrite PA'. cbn [next]. rewrite (mask_included_demand _ _ _ Pay Inc U).
    cbn [next]. rewrite V. eexists; split; [exact H|split; [reflexivity|apply mask_included_refl]].
  - intros pv H. apply next_done in H. destruct H as [l [L H]]. rewrite L.
    apply next_done in H. destruct H as [v [V H]].
    apply next_done in V. destruct V as [pa [PA V]].
    apply next_done in V. destruct V as [u [U V]].
    destruct (IHx _ PA) as [pa' [PA' [Pay Inc]]].
    rewrite PA'. cbn [next]. rewrite (mask_included_demand _ _ _ Pay Inc U).
    cbn [next]. rewrite V. eexists; split; [exact H|split; [reflexivity|apply mask_included_refl]].
  - intros pv H. apply next_done in H. destruct H as [l [L H]]. rewrite L.
    apply next_done in H. destruct H as [v [V H]].
    apply next_done in V. destruct V as [pu [PU V]].
    apply next_done in V. destruct V as [u [U V]].
    apply next_done in V. destruct V as [a0 [A0 V]].
    destruct (IHx1 _ PU) as [pu' [PU' [Pay1 Inc1]]].
    rewrite PU'. cbn [next]. rewrite (mask_included_demand _ _ _ Pay1 Inc1 U).
    cbn [next]. rewrite A0. cbn [next].
    destruct (short op a0).
    + rewrite V. eexists; split; [exact H|split; [reflexivity|apply mask_included_refl]].
    + apply next_done in V. destruct V as [p [P V]]. rewrite P. cbn [next].
      apply next_done in V. destruct V as [pt [PT V]].
      apply next_done in V. destruct V as [t [T V]].
      destruct (IHx2 _ PT) as [pt' [PT' [Pay2 Inc2]]].
      rewrite PT'. cbn [next]. rewrite (mask_included_demand _ _ _ Pay2 Inc2 T).
      cbn [next]. rewrite V. eexists; split; [exact H|split; [reflexivity|apply mask_included_refl]].
  - intros pv H. apply next_done in H. destruct H as [l [L H]]. rewrite L.
    apply next_done in H. destruct H as [v [V H]].
    apply next_done in V. destruct V as [pu [PU V]].
    apply next_done in V. destruct V as [u [U V]].
    apply next_done in V. destruct V as [a0 [A0 V]].
    destruct (IHx1 _ PU) as [pu' [PU' [Pay1 Inc1]]].
    rewrite PU'. cbn [next]. rewrite (mask_included_demand _ _ _ Pay1 Inc1 U).
    cbn [next]. rewrite A0. cbn [next].
    destruct (nonzero a0).
    + destruct (IHx2 _ V) as [v' [V' [Pay Inc]]].
      rewrite V'. cbn [next]. apply next_done in H. destruct H as [cx [CX [= <-]]].
      rewrite Pay, CX. eexists; split; [reflexivity|split; [reflexivity|exact Inc]].
    + destruct (IHx3 _ V) as [v' [V' [Pay Inc]]].
      rewrite V'. cbn [next]. apply next_done in H. destruct H as [cx [CX [= <-]]].
      rewrite Pay, CX. eexists; split; [reflexivity|split; [reflexivity|exact Inc]].
  - intros pv H. apply next_done in H. destruct H as [l [L H]]. rewrite L.
    apply next_done in H. destruct H as [v [V H]].
    apply next_done in V. destruct V as [vs [VS V]].
    rewrite (IHx _ VS). cbn [next]. rewrite V.
    eexists; split; [exact H|split; [reflexivity|apply mask_included_refl]].
  - intros pv H. apply next_done in H. destruct H as [l [L H]]. rewrite L.
    apply next_done in H. destruct H as [v [V H]].
    apply next_done in V. destruct V as [pa [PA V]].
    apply next_done in V. destruct V as [u [U V]].
    destruct (IHx _ PA) as [pa' [PA' [Pay Inc]]].
    rewrite PA'. cbn [next]. rewrite (mask_included_demand _ _ _ Pay Inc U).
    cbn [next]. rewrite V. eexists; split; [exact H|split; [reflexivity|apply mask_included_refl]].
  - intros pv H. apply next_done in H. destruct H as [l [L H]]. rewrite L.
    apply next_done in H. destruct H as [v [V H]].
    apply next_done in V. destruct V as [raw [RAW V]].
    apply next_done in V. destruct V as [p [P V]].
    apply next_done in V. destruct V as [w [W0 V]].
    apply next_done in V. destruct V as [u [U V]].
    destruct (IHx _ RAW) as [raw' [RAW' [Pay Inc]]].
    rewrite RAW'. cbn [next].
    assert (SB : exists p', selectBase (storageRooted x) raw' = Done p' /\
      partialPayload p' = partialPayload p /\ MaskIncluded (knownMask p) (knownMask p')).
    { destruct (storageRooted x); cbn [selectBase] in P |- *.
      - inversion P; subst. eexists; split; [reflexivity|split; assumption].
      - apply next_done in P. destruct P as [dv [DV [= <-]]].
        rewrite (mask_included_demand _ _ _ Pay Inc DV).
        eexists; split; [reflexivity|split; [reflexivity|apply mask_included_refl]]. }
    destruct SB as [p' [P' [PayP IncP]]].
    rewrite P'. cbn [next]. rewrite (IHx0 _ W0). cbn [next]. rewrite U. cbn [next].
    destruct (mask_included_project _ _ _ _ PayP IncP V) as [v' [V' [PayV IncV]]].
    rewrite V'. cbn [next]. apply next_done in H. destruct H as [cx [CX [= <-]]].
    rewrite PayV, CX. eexists; split; [reflexivity|split; [reflexivity|exact IncV]].
  - intros pv H. apply next_done in H. destruct H as [l [L H]]. rewrite L.
    apply next_done in H. destruct H as [v [V H]].
    apply next_done in V. destruct V as [raw [RAW V]].
    apply next_done in V. destruct V as [p [P V]].
    apply next_done in V. destruct V as [u [U V]].
    destruct (IHx _ RAW) as [raw' [RAW' [Pay Inc]]].
    rewrite RAW'. cbn [next].
    assert (SB : exists p', selectBase (storageRooted x) raw' = Done p' /\
      partialPayload p' = partialPayload p /\ MaskIncluded (knownMask p) (knownMask p')).
    { destruct (storageRooted x); cbn [selectBase] in P |- *.
      - inversion P; subst. eexists; split; [reflexivity|split; assumption].
      - apply next_done in P. destruct P as [dv [DV [= <-]]].
        rewrite (mask_included_demand _ _ _ Pay Inc DV).
        eexists; split; [reflexivity|split; [reflexivity|apply mask_included_refl]]. }
    destruct SB as [p' [P' [PayP IncP]]].
    rewrite P'. cbn [next]. rewrite U. cbn [next].
    destruct (mask_included_project _ _ _ _ PayP IncP V) as [v' [V' [PayV IncV]]].
    rewrite V'. cbn [next]. apply next_done in H. destruct H as [cx [CX [= <-]]].
    rewrite PayV, CX. eexists; split; [reflexivity|split; [reflexivity|exact IncV]].
  - intros pv H. apply next_done in H. destruct H as [l [L H]]. rewrite L.
    apply next_done in H. destruct H as [v [V H]].
    apply next_done in V. destruct V as [vs [VS V]].
    rewrite (IHx _ VS). cbn [next]. rewrite V.
    eexists; split; [exact H|split; [reflexivity|apply mask_included_refl]].
  - intros pv H. apply next_done in H. destruct H as [l [L H]]. rewrite L.
    apply next_done in H. destruct H as [v [V H]].
    apply next_done in V. destruct V as [pa [PA V]].
    apply next_done in V. destruct V as [u [U V]].
    destruct (IHx _ PA) as [pa' [PA' [Pay Inc]]].
    rewrite PA'. cbn [next]. rewrite (mask_included_demand _ _ _ Pay Inc U).
    cbn [next]. rewrite V. eexists; split; [exact H|split; [reflexivity|apply mask_included_refl]].
  - intros pv H. apply next_done in H. destruct H as [l [L H]]. rewrite L.
    apply next_done in H. destruct H as [v [V H]].
    apply next_done in V. destruct V as [vs [VS V]].
    rewrite (IHx _ VS). cbn [next]. rewrite V.
    eexists; split; [exact H|split; [reflexivity|apply mask_included_refl]].
  - apply completes_refl.
  - intros vs H. apply next_done in H. destruct H as [pa [PA H]].
    apply next_done in H. destruct H as [u [U H]].
    destruct (IHx _ PA) as [pa' [PA' [Pay Inc]]].
    rewrite PA'. cbn [next]. rewrite (mask_included_demand _ _ _ Pay Inc U).
    cbn [next]. exact (completes_next _ _ _ _ IHx0 (fun _ => completes_refl _) _ H).
  - intros w H. apply next_done in H. destruct H as [pa [PA H]].
    apply next_done in H. destruct H as [u [U H]].
    destruct (IHx _ PA) as [pa' [PA' [Pay Inc]]].
    rewrite PA'. cbn [next]. rewrite (mask_included_demand _ _ _ Pay Inc U).
    cbn [next]. exact H.
  - apply completes_refl.
  - intros w H. apply next_done in H. destruct H as [pa [PA H]].
    apply next_done in H. destruct H as [u [U H]].
    destruct (IHx _ PA) as [pa' [PA' [Pay Inc]]].
    rewrite PA'. cbn [next]. rewrite (mask_included_demand _ _ _ Pay Inc U).
    cbn [next]. exact H.
  - intros w H. apply next_done in H. destruct H as [pa [PA H]].
    apply next_done in H. destruct H as [u [U H]].
    destruct (IHx _ PA) as [pa' [PA' [Pay Inc]]].
    rewrite PA'. cbn [next]. rewrite (mask_included_demand _ _ _ Pay Inc U).
    cbn [next]. exact H.
Qed.

Lemma partial_context_demand d owner run context actual x :
  PartialContextExtends context actual ->
  Completes (evalDemand d owner run (fullEnv context) x)
    (evalDemand d owner run actual x).
Proof.
  intros E v H. unfold evalDemand in H |- *.
  apply next_done in H. destruct H as [pv [EV D]].
  destruct (partial_context_eval d owner run context actual x E pv EV)
    as [pv' [EV' [Pay Inc]]].
  rewrite EV'. cbn [next]. eapply mask_included_demand; eassumption.
Qed.

Lemma partial_context_window d owner run context actual s :
  PartialContextExtends context actual ->
  Completes (runWindow d owner run (fullEnv context) s)
    (runWindow d owner run actual s).
Proof.
  intro E. destruct s; cbn [runWindow];
    fold (evalPartial d owner run (fullEnv context)) (evalPartial d owner run actual);
    [|apply completes_refl| |];
    intros w H; apply next_done in H; destruct H as [pa [PA H]];
    apply next_done in H; destruct H as [u [U H]];
    destruct (partial_context_eval d owner run context actual _ E pa PA) as [pa' [PA' [Pay Inc]]];
    rewrite PA'; cbn [next]; rewrite (mask_included_demand _ _ _ Pay Inc U); cbn [next]; exact H.
Qed.

Lemma partial_context_target d owner run context actual x :
  PartialContextExtends context actual ->
  Completes (resolvePartialTarget d owner run (fullEnv context) x)
    (resolvePartialTarget d owner run actual x).
Proof.
  intro E. induction x using LValue_mut with
    (P0 := fun xs => Completes (resolvePartialTargets d owner run (fullEnv context) xs)
      (resolvePartialTargets d owner run actual xs));
    cbn [resolvePartialTarget resolvePartialTargets];
    repeat first [
      apply completes_refl |
      apply completes_next; [|intro] |
      apply partial_context_window; exact E |
      exact IHx | exact IHx0
    ].
Qed.

Theorem masked_contextual_window_unique d owner n h context actual s w w' :
  PartialContextExtends context actual ->
  runWindow d owner (statementBody (runStmtPartial d owner n)) (fullEnv context) s = Done w ->
  runWindow d owner (statementBody (runStmtPartial d owner h)) actual s = Done w' ->
  w = w'.
Proof.
  intros E A B.
  assert (A' : runWindow d owner (statementBody (runStmtPartial d owner (n+h)%nat)) (fullEnv context) s = Done w).
  { rewrite <- (masked_window_height d owner n (n+h)%nat (fullEnv context) s ltac:(lia)) by congruence. exact A. }
  assert (B' : runWindow d owner (statementBody (runStmtPartial d owner (n+h)%nat)) actual s = Done w').
  { rewrite <- (masked_window_height d owner h (n+h)%nat actual s ltac:(lia)) by congruence. exact B. }
  pose proof (partial_context_window d owner (statementBody (runStmtPartial d owner (n+h)%nat))
    context actual s E w A') as C. congruence.
Qed.

Definition contextualSegment d owner height context t s :=
  take layout <- require (shapeOf d t);
  take w <- runWindow d owner (statementBody (runStmtPartial d owner height)) (fullEnv context) s;
  locate d t layout w.

Definition contextualSelectAccess d owner height context a t s extra :=
  narrow a (shapeOf d t) extra
    (fun _ => contextualSegment d owner height context t s).

Theorem contextual_segment_agreement d owner n h context actual t s w region :
  PartialContextExtends context actual ->
  runWindow d owner (statementBody (runStmtPartial d owner h)) actual s = Done w ->
  contextualSegment d owner n context t s = Done region ->
  (take layout <- require (shapeOf d t); locate d t layout w) = Done region.
Proof.
  intros E R P. unfold contextualSegment in P.
  apply next_done in P. destruct P as [layout [L P]].
  apply next_done in P. destruct P as [probe [Q P]].
  pose proof (masked_contextual_window_unique d owner n h context actual s probe w E Q R) as ->.
  rewrite L. exact P.
Qed.

Theorem masked_static_window_unique d owner h env s w w' :
  WF d ->
  runWindow d (ne_head (design_roots d))
    (statementBody (runStmtPartial d (ne_head (design_roots d)) (List.length (function_table d) + 32)%nat))
    (fullEnv emptyEnv) s = Done w ->
  runWindow d owner (statementBody (runStmtPartial d owner h)) env s = Done w' ->
  w = w'.
Proof.
  intros W A B.
  set (n := (List.length (function_table d) + 32)%nat) in *.
  assert (A' : runWindow d (ne_head (design_roots d))
    (statementBody (runStmtPartial d (ne_head (design_roots d)) (n+h)%nat)) (fullEnv emptyEnv) s = Done w).
  { rewrite <- (masked_window_height d (ne_head (design_roots d)) n (n+h)%nat (fullEnv emptyEnv) s ltac:(lia)) by congruence. exact A. }
  assert (B' : runWindow d owner (statementBody (runStmtPartial d owner (n+h)%nat)) env s = Done w').
  { rewrite <- (masked_window_height d owner h (n+h)%nat env s ltac:(lia)) by congruence. exact B. }
  assert (C : Completes
    (runWindow d (ne_head (design_roots d)) (statementBody (runStmtPartial d (ne_head (design_roots d)) (n+h)%nat)) (fullEnv emptyEnv) s)
    (runWindow d owner (statementBody (runStmtPartial d owner (n+h)%nat)) env s)).
  { destruct s; cbn [runWindow];
      fold (evalPartial d (ne_head (design_roots d)) (statementBody (runStmtPartial d (ne_head (design_roots d)) (n+h)%nat)) (fullEnv emptyEnv))
           (evalPartial d owner (statementBody (runStmtPartial d owner (n+h)%nat)) env);
      [|apply completes_refl| |];
      intros r Hr; apply next_done in Hr; destruct Hr as [pa [PA Hr]];
      apply next_done in Hr; destruct Hr as [u [U Hr]];
      destruct (masked_empty_eval d W (n+h)%nat (ne_head (design_roots d)) owner env _ pa PA)
        as [pa' [PA' [Pay Inc]]];
      rewrite PA'; cbn [next]; rewrite (mask_included_demand _ _ _ Pay Inc U); cbn [next]; exact Hr. }
  specialize (C _ A'). congruence.
Qed.
