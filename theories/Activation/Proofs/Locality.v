Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap Cyclith.Activation.Exec.Operands Cyclith.Activation.Exec.Operators Cyclith.Activation.Exec.Eval Cyclith.Activation.Exec.Address Cyclith.Activation.Exec.Deposit Cyclith.Activation.Exec.Assignment Cyclith.Activation.Exec.Control Cyclith.Activation.Exec.Statement.
Require Import Cyclith.Activation.Spec.Storage Cyclith.Activation.Spec.Operands Cyclith.Activation.Spec.Operators Cyclith.Activation.Spec.Eval Cyclith.Activation.Spec.Address Cyclith.Activation.Spec.Deposit Cyclith.Activation.Spec.Assignment Cyclith.Activation.Spec.Control Cyclith.Activation.Spec.Statement Cyclith.Activation.Spec.Claims.
Require Import Cyclith.Activation.Proofs.StorageLaws Cyclith.Activation.Proofs.Operands Cyclith.Activation.Proofs.Eval Cyclith.Activation.Proofs.Address Cyclith.Activation.Proofs.Deposit Cyclith.Activation.Proofs.Assignment Cyclith.Activation.Proofs.Control Cyclith.Activation.Proofs.Statement.
Import ListNotations.

Lemma store_equiv e f a v after : EnvEquiv e f -> store e a v = Done after ->
  exists other, store f a v = Done other /\ EnvEquiv after other.
Proof.
  intros E. destruct a; cbn [store]; rewrite next_done.
  1: { intros [x [X [= <-]]]. rewrite X. eexists. split; [reflexivity|now apply bind_equiv]. }
  all: intros [ws [A D]]; rewrite A; cbn [next]; clear A; revert e f E D;
    induction ws as [|w tail IH]; intros e f E D; cbn [deposit] in *;
    [injection D as <-; now exists f|]; apply next_done in D; destruct D as [mid [B D]];
    apply deposited in B; destruct B as [x [X [W [L [H Z]]]]];
    destruct (writeLeaf_equiv _ _ _ _ _ E Z) as [nextEnv [Y F]];
    assert (C : depositOne f w = Done nextEnv) by
      (apply deposited; exists x; rewrite <- (readLeaf_equiv _ _ _ E); auto);
    rewrite C; exact (IH mid nextEnv F D).
Qed.
Theorem commit_equiv : CommitEquiv.
Proof.
  unfold CommitEquiv. intros e f ws after. revert e f. induction ws as [|[a v] tail IH];
    intros e f E D; cbn [commitWrites] in *; [injection D as <-; now exists f|].
  apply next_done in D. destruct D as [mid [B D]].
  destruct (store_equiv _ _ _ _ _ E B) as [other [A F]]. rewrite A. exact (IH mid other F D).
Qed.
Lemma forget_equiv e f i : EnvEquiv e f -> EnvEquiv (forgetLocal e i) (forgetLocal f i).
Proof.
  intros E a. destruct (sameSlot a (LocalSlot i)) eqn:A.
  - destruct a; cbn [sameSlot] in A; try discriminate. destruct (symbol_id_eq_dec _ _) as [->|];
      [now rewrite (proj1 (local_fresh e i)), (proj1 (local_fresh f i))|discriminate].
  - assert (D : a <> LocalSlot i) by (intro T; rewrite T in A; cbn [sameSlot] in A;
      destruct (symbol_id_eq_dec i i); congruence).
    now rewrite (proj2 (local_fresh e i) a D),(proj2 (local_fresh f i) a D),E.
Qed.
Lemma visit_equiv d dims j e f mid : EnvEquiv e f -> visit d dims j e = Some mid ->
  exists other, visit d dims j f = Some other /\ EnvEquiv mid other.
Proof.
  revert j e f. induction dims as [|dim tail IH]; intros j e f E; cbn [visit].
  - intros [= <-]. now exists f.
  - destruct (iterator_symbol dim) as [i|]; [|apply IH; exact E].
    destruct (table_lookup _ _ _) as [s|]; [|discriminate].
    destruct (packedAtb _ _) as [p|]; [|discriminate]. apply IH. now apply bind_equiv.
Qed.
Section Locality.
Context (d : TypedDesign) (owner : InstanceId) (run : Runner).
Lemma expr_equiv e f x : EnvEquiv e f -> runExpr d owner run e x = runExpr d owner run f x.
Proof. intro E. apply expression_local. intros i s a _ _ _. apply E. Qed.
Lemma target_equiv e f x : EnvEquiv e f -> resolveTarget d owner run e x = resolveTarget d owner run f x.
Proof.
  intro E. induction x as [ann i|ann y Y sel|ann y Y fi|ann ys Y| |y Y ys T] using LValue_mut with
    (P0 := fun xs => resolveTargets d owner run e xs = resolveTargets d owner run f xs);
    cbn [resolveTarget resolveTargets];
    fold (resolveTarget d owner run e) (resolveTarget d owner run f)
      (resolveTargets d owner run e) (resolveTargets d owner run f); rewrite ?Y,?T; try reflexivity.
  all: try (destruct sel; cbn [runWindow]; fold (runExpr d owner run e) (runExpr d owner run f);
    try reflexivity; rewrite (expr_equiv e f _ E); reflexivity).
Qed.
Lemma capture_equiv e f s a v : EnvEquiv e f ->
  (match s with SAssign x => RhsForm x | _ => True end) ->
  captureWrite d owner run e s = Done (a,v) -> captureWrite d owner run f s = Done (a,v).
Proof.
  intros E W. destruct s as [| | |x|ann l op form cv| | | | | |]; try discriminate.
  - rewrite !assign_pair. intros [A V]. rewrite <- (target_equiv _ _ _ E). split; [exact A|].
    rewrite (rhs_observation _ _ _ _ _ _ W A) in V.
    rewrite (rhs_observation d owner run f x a W ltac:(rewrite <- (target_equiv _ _ _ E); exact A)).
    now rewrite <- (expr_equiv _ _ _ E).
  - rewrite !update_pair. intros [A V]. rewrite <- (target_equiv _ _ _ E). split; [exact A|].
    unfold runUpdate in *. rewrite (target_observation _ _ _ _ _ _ A) in V.
    rewrite (target_observation d owner run f l a ltac:(rewrite <- (target_equiv _ _ _ E); exact A)).
    now rewrite <- (expr_equiv _ _ _ E).
Qed.
Lemma choice_equiv e f sel q xs fallback found : EnvEquiv e f ->
  choose d owner run e sel q xs fallback found = choose d owner run f sel q xs fallback found.
Proof.
  intro E. assert (T : forall t, runTest d owner run e sel t = runTest d owner run f sel t).
  { intros [x|ls]; destruct sel as [[m a]|]; cbn [runTest]; try reflexivity.
    - now rewrite (expr_equiv _ _ _ E).
    - generalize (items ls). intro labels. induction labels as [|l tail IH]; cbn [runItem]; [reflexivity|].
      assert (L : runLabel d owner run e m a l = runLabel d owner run f m a l).
      { destruct l,m; cbn [runLabel]; try reflexivity. now rewrite (expr_equiv _ _ _ E). }
      now rewrite L,IH. }
  revert found. induction xs as [|[t s] tail IH]; intro found; cbn [choose]; [reflexivity|].
  rewrite T. now rewrite !IH.
Qed.
Definition RespectsEnv (a : Command) := forall e f out ws, EnvEquiv e f -> a e = Done (out,ws) ->
  exists other, a f = Done (other,ws) /\ ExitEquiv out other.
Lemma skip_local : RespectsEnv skip.
Proof. intros e f out ws E [= <- <-]. exists (FellThrough f). split; [reflexivity|exact E]. Qed.
Lemma then_local a b : RespectsEnv a -> RespectsEnv b -> RespectsEnv (followedBy a b).
Proof.
  intros A B e f out ws E. unfold followedBy. rewrite next_done. intros [[first prefix] [X Y]].
  destruct (A _ _ _ _ E X) as [other [Z F]]. rewrite Z. destruct first as [v|mid], other as [u|nextEnv];
    cbn [ExitEquiv next fst snd] in *; try contradiction.
  - injection Y as <- <-. exists (Returned u). split; [reflexivity|exact F].
  - apply next_done in Y. destruct Y as [[last rest] [C [= <- <-]]].
    destruct (B _ _ _ _ F C) as [other [D G]]. rewrite D. now exists other.
Qed.
Lemma loop_local (test : Probe) a n j : RespectsEnv a ->
  (forall i e f next, EnvEquiv e f -> test i e = Done next -> match next with
   | None => test i f = Done None
   | Some start => exists other, test i f = Done (Some other) /\ EnvEquiv start other end) ->
  RespectsEnv (iterate test a n j).
Proof.
  intros A T. revert j. induction n as [|n IH]; intros j e f out ws E;
    cbn [iterate]; rewrite next_done; intros [[start|] [X Y]]; specialize (T _ _ _ _ E X);
    try discriminate; try solve [rewrite T; exact (skip_local _ _ _ _ E Y)].
  destruct T as [other [Z F]]. rewrite Z. exact (then_local _ _ A (IH _) _ _ _ _ F Y).
Qed.
Lemma issue_local s kind : (match s with SAssign x => RhsForm x | _ => True end) ->
  RespectsEnv (fun e => issueWrite d owner run e s kind).
Proof.
  intros W e f out ws E. unfold issueWrite. rewrite next_done. intros [[a v] [A B]].
  rewrite (capture_equiv _ _ _ _ _ E W A). destruct kind; cbn [next fst snd] in *.
  - apply next_done in B. destruct B as [mid [X [= <- <-]]].
    destruct (store_equiv _ _ _ _ _ E X) as [other [Y F]]. rewrite Y. exists (FellThrough other). split; [reflexivity|exact F].
  - injection B as <- <-. exists (FellThrough f). split; [reflexivity|exact E].
Qed.
Context (step : Executor) (M : forall s, RespectsEnv (step s)).
Lemma seq_local xs : RespectsEnv (runSeq step xs).
Proof. induction xs; cbn [runSeq]; [apply skip_local|apply then_local; auto]. Qed.
Lemma branch_local sel q cs : RespectsEnv (branch d owner run step sel q cs).
Proof.
  intros e f out ws E. unfold branch. rewrite (choice_equiv _ _ _ _ _ _ _ E).
  destruct (choose _ _ _ _ _ _ _ _ _) as [[s|]| | | |]; try discriminate;
    [exact (M _ _ _ _ _ E)|exact (skip_local _ _ _ _ E)].
Qed.
Lemma execute_local n s : RespectsEnv (execute d owner run step n s).
Proof.
  destruct s as [| |ann i init|a| |ann q x y no|ann mode q x arms|ann k init stop steps loop|
    ann k x dims loop|ann x loop|ann value]; unfold execute.
  - apply skip_local.
  - apply seq_local.
  - intros e f out ws E. unfold declareLocal. destruct (table_lookup symbol_id_eq_dec i (symbol_table d)) as [decl|]; [|discriminate].
    cbn [require next]. pose proof (forget_equiv e f i E) as F.
    destruct (symbol_lifetime decl),init as [x|]; cbn [next]; try discriminate.
    + exact (skip_local _ _ _ _ E).
    + rewrite (expr_equiv _ _ _ F). destruct (runExpr _ _ _ _ _); try discriminate.
      exact (skip_local _ _ _ _ (bind_equiv _ _ _ _ F)).
    + exact (skip_local _ _ _ _ F).
  - destruct (rhsFormb a) eqn:B; [apply issue_local; exact (rhsFormb_sound a B)|intros e f out ws E; discriminate].
  - apply issue_local. exact I.
  - apply branch_local.
  - intros e f out ws E. rewrite (expr_equiv _ _ _ E).
    destruct (runExpr _ _ _ _ _) as [[a|vs]| | | |]; try discriminate. exact (branch_local _ _ _ _ _ _ _ E).
  - apply then_local; [apply seq_local|]. apply loop_local; [apply then_local; [apply M|apply seq_local]|].
    intros j e f opt E. destruct stop; cbn [forTest].
    + rewrite (expr_equiv _ _ _ E). destruct (runExpr _ _ _ _ _) as [[a|vs]| | | |]; try discriminate.
      cbn [next packedValue]. destruct (nonzero a); intros [= <-]; [now exists f|reflexivity].
    + intros [= <-]. now exists f.
  - apply loop_local; [apply M|]. intros j e f opt E. unfold eachTest. destruct (N.ltb _ _).
    + rewrite next_done. intros [mid [A [= <-]]]. apply require_done in A.
      destruct (visit_equiv _ _ _ _ _ _ E A) as [other [B F]]. rewrite B. now exists other.
    + intros [= <-]. reflexivity.
  - intros e f out ws E. rewrite (expr_equiv _ _ _ E). destruct (runExpr _ _ _ _ _) as [v| | | |];
      try discriminate. cbn [next]. destruct (asIndex _ _ _) as [z| | | |]; try discriminate.
    assert (T : forall j u v opt, EnvEquiv u v -> repeatTest (Z.to_N z) j u = Done opt ->
      match opt with None => repeatTest (Z.to_N z) j v = Done None
      | Some a => exists b, repeatTest (Z.to_N z) j v = Done (Some b) /\ EnvEquiv a b end).
    { intros j u v' opt F. unfold repeatTest. destruct (N.ltb _ _); intros [= <-]; [now exists v'|reflexivity]. }
    exact (loop_local _ _ n 0%N (M loop) T _ _ _ _ E).
  - intros e f out ws E. destruct value; [|discriminate]. rewrite (expr_equiv _ _ _ E).
    destruct (runExpr _ _ _ _ _) as [v| | | |]; try discriminate. intros [= <- <-]. exists (Returned v). split; reflexivity.
Qed.
End Locality.
Theorem statement_equiv : StatementEquiv.
Proof.
  unfold StatementEquiv. intros d owner h. induction h as [|n IH]; intros s e f out ws E; [discriminate|].
  cbn [runStmt]. exact (execute_local d owner (statementBody (runStmt d owner n)) _ IH n s e f out ws E).
Qed.
