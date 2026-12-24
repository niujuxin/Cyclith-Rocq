From Stdlib Require Import List.
Require Import Cyclith.Check.Core.CoreWF.
From Cyclith.Activation.Exec Require Import
  SzBits Value HMap Operands Operators Eval Address Deposit Assignment Control Statement Output.
From Cyclith.Activation.Spec Require Import Storage Operands Operators Address Control Statement.
From Cyclith.Activation.Proofs Require Import
  Operands StorageLaws Eval Address Deposit Statement.
Import ListNotations.

Definition EnvLe (e f : Env) := forall k v,
  lookup e k = Some v -> lookup f k = Some v.
Definition SuccessLe {A} (a b : Result A) := forall v, a = Done v -> b = Done v.
Lemma success_refl {A} (a : Result A) : SuccessLe a a.
Proof. intros v H; exact H. Qed.
Lemma success_next {A B} (a b : Result A) (k l : A -> Result B) :
  SuccessLe a b -> (forall v, SuccessLe (k v) (l v)) ->
  SuccessLe (next a k) (next b l).
Proof.
  intros H K v D. apply next_done in D. destruct D as [x [X D]].
  rewrite (H _ X). exact (K _ _ D).
Qed.
Lemma env_le_refl e : EnvLe e e.
Proof. intros k v H; exact H. Qed.
Lemma env_le_trans e f g : EnvLe e f -> EnvLe f g -> EnvLe e g.
Proof. intros E F k v H; auto. Qed.
Definition flat_slot_dec : forall a b : Slot, {a=b}+{a<>b}.
Proof. decide equality; apply symbol_id_eq_dec. Defined.
Lemma bind_le e f k v : EnvLe e f -> EnvLe (bind e k v) (bind f k v).
Proof.
  intros E a x. destruct (flat_slot_dec k a) as [<-|D].
  - now rewrite !lookup_bind.
  - rewrite !lookup_other by assumption. apply E.
Qed.
Lemma readLeaf_le e f a x : EnvLe e f -> readLeaf e a = Some x -> readLeaf f a = Some x.
Proof.
  intros E. unfold readLeaf. destruct (lookup e (slot a)) as [v|] eqn:V;
    [rewrite (E _ _ V); auto|discriminate].
Qed.
Lemma writeLeaf_le e f a y after : EnvLe e f -> writeLeaf e a y = Some after ->
  exists other, writeLeaf f a y = Some other /\ EnvLe after other.
Proof.
  intros E. unfold writeLeaf. destruct (lookup e (slot a)) as [v|] eqn:V; [|discriminate].
  rewrite (E _ _ V). destruct (replaceLeaf _ _ _) as [u|]; [|discriminate].
  intros [= <-]. eexists; split; [reflexivity|now apply bind_le].
Qed.
Lemma store_le e f a v after : EnvLe e f -> store e a v = Done after ->
  exists other, store f a v = Done other /\ EnvLe after other.
Proof.
  intros E. destruct a; cbn [store]; rewrite next_done.
  1: { intros [x [X [= <-]]]. rewrite X. eexists; split; [reflexivity|now apply bind_le]. }
  all: intros [ws [A D]]; rewrite A; cbn [next]; clear A; revert e f E D;
    induction ws as [|w tail IH]; intros e f E D; cbn [deposit] in *;
    [injection D as <-; exists f; auto|]; apply next_done in D; destruct D as [mid [B D]];
    apply deposited in B; destruct B as [x [X [W [L [H Z]]]]];
    destruct (writeLeaf_le _ _ _ _ _ E Z) as [nextEnv [Y F]];
    assert (C : depositOne f w = Done nextEnv) by
      (apply deposited; exists x; repeat split; auto; eapply readLeaf_le; eauto);
    rewrite C; exact (IH mid nextEnv F D).
Qed.
Lemma visit_le d dims j e f mid : EnvLe e f -> visit d dims j e = Some mid ->
  exists other, visit d dims j f = Some other /\ EnvLe mid other.
Proof.
  revert j e f. induction dims as [|dim tail IH]; intros j e f E; cbn [visit].
  - intros [= <-]. exists f; auto.
  - destruct (iterator_symbol dim) as [i|]; [|apply IH; exact E].
    destruct (table_lookup _ _ _) as [s|]; [|discriminate].
    destruct (packedAtb _ _) as [p|]; [|discriminate]. apply IH. now apply bind_le.
Qed.
Lemma fresh_le e f : EnvLe e f -> EnvLe (freshFrame e) (freshFrame f).
Proof. intros E [i|i] v; [exact (E (InstanceSlot i) v)|rewrite fresh_local; discriminate]. Qed.
Lemma forget_le e f i : EnvLe e f -> EnvLe (forgetLocal e i) (forgetLocal f i).
Proof.
  intros E a v. destruct (flat_slot_dec (LocalSlot i) a) as [<-|D].
  - rewrite (proj1 (local_fresh e i)); discriminate.
  - rewrite (proj2 (local_fresh e i) a ltac:(congruence)),
      (proj2 (local_fresh f i) a ltac:(congruence)). apply E.
Qed.
Lemma fetch_le e f k : EnvLe e f -> SuccessLe (fetch (lookup e k)) (fetch (lookup f k)).
Proof.
  intros E v D. apply fetch_done in D. rewrite (E _ _ D). reflexivity.
Qed.
Lemma runRead_le d owner e f i l : EnvLe e f ->
  SuccessLe (runRead d owner e i l) (runRead d owner f i l).
Proof.
  intro E. unfold runRead. apply success_next; [apply success_refl|intro s].
  destruct (static_value s); [apply success_refl|].
  apply success_next; [apply success_refl|intro k].
  apply success_next; [now apply fetch_le|intro; apply success_refl].
Qed.
Local Ltac chains := repeat first [assumption | apply success_refl |
  solve [apply runRead_le; assumption] |
  apply success_next; [|intro]].
Lemma runExpr_le d owner run e f x : EnvLe e f ->
  SuccessLe (runExpr d owner run e x) (runExpr d owner run f x).
Proof.
  intro E. induction x using Expr_mut with
    (P0 := fun xs => SuccessLe (runArgs d owner run e xs) (runArgs d owner run f xs))
    (P1 := fun s => SuccessLe (runWindow d owner run e s) (runWindow d owner run f s));
    cbn [runExpr runArgs runWindow]; chains.
  - destruct (short _ _); chains.
  - destruct (nonzero _); chains.
Qed.
Lemma runWindow_le d owner run e f s : EnvLe e f ->
  SuccessLe (runWindow d owner run e s) (runWindow d owner run f s).
Proof. intro E. destruct s; cbn [runWindow]; chains; now apply runExpr_le. Qed.
Lemma resolveTarget_le d owner run e f x : EnvLe e f ->
  SuccessLe (resolveTarget d owner run e x) (resolveTarget d owner run f x).
Proof.
  intro E. induction x using LValue_mut with
    (P0 := fun xs => SuccessLe (resolveTargets d owner run e xs) (resolveTargets d owner run f xs));
    cbn [resolveTarget resolveTargets]; chains; now apply runWindow_le.
Qed.
Lemma readAddress_le e f a : EnvLe e f ->
  SuccessLe (readAddress e a) (readAddress f a).
Proof.
  intro E. induction a using Address_mut with
    (P0 := fun aa => SuccessLe (readAddresses e aa) (readAddresses f aa));
    cbn [readAddress readAddresses]; chains; now apply fetch_le.
Qed.
Lemma captureOutput_le d owner run e f binding childValue : EnvLe e f ->
  SuccessLe (captureOutput d owner run e binding childValue)
    (captureOutput d owner run f binding childValue).
Proof.
  intro E. destruct binding; cbn [captureOutput]; chains; now apply resolveTarget_le.
Qed.

Section FlatCapture.
Context (d : TypedDesign) (owner : InstanceId) (run : Runner).
Lemma runCompound_le e f old newer ctx : EnvLe e f -> SuccessLe old newer ->
  SuccessLe (runCompound d owner run e old ctx) (runCompound d owner run f newer ctx).
Proof.
  intros E O. assert (C : forall x, SuccessLe (runCaptured d old x) (runCaptured d newer x)).
  { intro x. induction x; cbn [runCaptured]; [exact O|]. unfold castResult, atType; chains. }
  induction ctx; cbn [runCompound]; unfold castResult, atType; chains;
    first [apply C|now apply runExpr_le].
Qed.
Lemma captureWrite_le e f s : EnvLe e f ->
  SuccessLe (captureWrite d owner run e s) (captureWrite d owner run f s).
Proof.
  intro E. destruct s; cbn [captureWrite]; try apply success_refl.
  all: apply success_next; [now apply resolveTarget_le|intro a].
  - unfold runRhs. destruct (assignment_rhs _).
    + apply success_next; [now apply runExpr_le|intro; apply success_refl].
    + apply success_next; [apply runCompound_le; [exact E|now apply readAddress_le]|intro; apply success_refl].
  - apply success_next; [|intro; apply success_refl].
    unfold runUpdate. apply success_next; [now apply readAddress_le|intro]; chains.
Qed.
Lemma choice_le e f sel q xs fallback found : EnvLe e f ->
  SuccessLe (choose d owner run e sel q xs fallback found)
    (choose d owner run f sel q xs fallback found).
Proof.
  intro E. assert (T : forall t, SuccessLe (runTest d owner run e sel t) (runTest d owner run f sel t)).
  { intros [x|ls]; destruct sel as [[m a]|]; cbn [runTest]; try apply success_refl.
    - apply success_next; [now apply runExpr_le|intro]; chains.
    - generalize (items ls). intro labels. induction labels as [|l tail IH]; cbn [runItem]; [apply success_refl|].
      apply success_next.
      + destruct l,m; cbn [runLabel]; try apply success_refl.
        apply success_next; [now apply runExpr_le|intro]; chains.
      + intros []; chains. }
  revert found. induction xs as [|[t s] tail IH]; intro found; cbn [choose]; [apply success_refl|].
  apply success_next; [apply T|]. intros []; [destruct (exclusive q),found|]; chains; apply IH.
Qed.
End FlatCapture.

Definition ExitLe a b := match a,b with
  | Returned v, Returned u => v = u
  | FellThrough e, FellThrough f => EnvLe e f
  | _,_ => False end.
Definition CommandLe (a : Command) := forall e f out ws,
  EnvLe e f -> a e = Done (out,ws) ->
  exists other, a f = Done (other,ws) /\ ExitLe out other.
Lemma skip_le : CommandLe skip.
Proof. intros e f out ws E [= <- <-]. exists (FellThrough f); auto. Qed.
Lemma followedBy_le a b : CommandLe a -> CommandLe b -> CommandLe (followedBy a b).
Proof.
  intros A B e f out ws E. unfold followedBy. rewrite next_done.
  intros [[first prefix] [X Y]]. destruct (A _ _ _ _ E X) as [other [Z F]].
  rewrite Z. destruct first as [v|mid], other as [u|nextEnv];
    cbn [ExitLe next fst snd] in *; try contradiction.
  - injection Y as <- <-. exists (Returned u); auto.
  - apply next_done in Y. destruct Y as [[last rest] [C [= <- <-]]].
    destruct (B _ _ _ _ F C) as [other [D G]]. rewrite D. now exists other.
Qed.
Lemma iterate_le (test : Probe) a n j : CommandLe a ->
  (forall i e f next, EnvLe e f -> test i e = Done next -> match next with
   | None => test i f = Done None
   | Some start => exists other, test i f = Done (Some other) /\ EnvLe start other end) ->
  CommandLe (iterate test a n j).
Proof.
  intros A T. revert j. induction n as [|n IH]; intros j e f out ws E;
    cbn [iterate]; rewrite next_done; intros [[start|] [X Y]]; specialize (T _ _ _ _ E X);
    try discriminate; try solve [rewrite T; exact (skip_le _ _ _ _ E Y)].
  destruct T as [other [Z F]]. rewrite Z. exact (followedBy_le _ _ A (IH _) _ _ _ _ F Y).
Qed.
Section FlatStatement.
Context (d : TypedDesign) (owner : InstanceId) (run : Runner).
Lemma issue_le s kind : CommandLe (fun e => issueWrite d owner run e s kind).
Proof.
  intros e f out ws E. unfold issueWrite. rewrite next_done. intros [[a v] [A B]].
  rewrite (captureWrite_le _ _ _ _ _ _ E _ A). destruct kind; cbn [next fst snd] in *.
  - apply next_done in B. destruct B as [mid [X [= <- <-]]].
    destruct (store_le _ _ _ _ _ E X) as [other [Y F]]. rewrite Y.
    exists (FellThrough other); auto.
  - injection B as <- <-. exists (FellThrough f); auto.
Qed.
Context (step : Executor) (M : forall s, CommandLe (step s)).
Lemma seq_le xs : CommandLe (runSeq step xs).
Proof. induction xs; cbn [runSeq]; [apply skip_le|apply followedBy_le; auto]. Qed.
Lemma branch_le sel q cs : CommandLe (branch d owner run step sel q cs).
Proof.
  intros e f out ws E. unfold branch. rewrite next_done. intros [[s|] [A B]];
    rewrite (choice_le _ _ _ _ _ _ _ _ _ _ E _ A);
    [exact (M s _ _ _ _ E B)|exact (skip_le _ _ _ _ E B)].
Qed.
Lemma execute_le n s : CommandLe (execute d owner run step n s).
Proof.
  destruct s as [| |ann i init|a| |ann q x y no|ann mode q x arms|ann k init stop steps loop|
    ann k x dims loop|ann x loop|ann value]; unfold execute.
  - apply skip_le.
  - apply seq_le.
  - intros e f out ws E. unfold declareLocal.
    destruct (table_lookup symbol_id_eq_dec i (symbol_table d)) as [decl|]; [|discriminate].
    cbn [require next]. pose proof (forget_le e f i E) as F.
    destruct (symbol_lifetime decl),init as [x|]; cbn [next]; try discriminate.
    + exact (skip_le _ _ _ _ E).
    + rewrite next_done. intros [after [V B]]. apply next_done in V.
      destruct V as [v [V [= <-]]]. rewrite (runExpr_le _ _ _ _ _ _ F _ V).
      exact (skip_le _ _ _ _ (bind_le _ _ (LocalSlot i) v F) B).
    + exact (skip_le _ _ _ _ F).
  - destruct (rhsFormb a); [apply issue_le|intros e f out ws E; discriminate].
  - apply issue_le.
  - apply branch_le.
  - intros e f out ws E. rewrite next_done. intros [v [V B]].
    rewrite (runExpr_le _ _ _ _ _ _ E _ V). destruct v as [a|vs]; [|discriminate].
    exact (branch_le _ _ _ _ _ _ _ E B).
  - apply followedBy_le; [apply seq_le|]. apply iterate_le; [apply followedBy_le; [apply M|apply seq_le]|].
    intros j e f opt E. destruct stop; cbn [forTest].
    + rewrite next_done. intros [v [V B]]. rewrite (runExpr_le _ _ _ _ _ _ E _ V).
      destruct v as [a|vs]; [|discriminate]. cbn [next packedValue] in *.
      destruct (nonzero a); injection B as <-; [exists f; auto|reflexivity].
    + intros [= <-]. exists f; auto.
  - apply iterate_le; [apply M|]. intros j e f opt E. unfold eachTest. destruct (N.ltb _ _).
    + rewrite next_done. intros [mid [A [= <-]]]. apply require_done in A.
      destruct (visit_le _ _ _ _ _ _ E A) as [other [B F]]. rewrite B. exists other; auto.
    + intros [= <-]. reflexivity.
  - intros e f out ws E. rewrite next_done. intros [v [V B]].
    rewrite (runExpr_le _ _ _ _ _ _ E _ V). cbn [next].
    apply next_done in B. destruct B as [z [Z B]]. rewrite Z. cbn [next].
    eapply iterate_le; [apply M| |exact E|exact B].
    intros j u v' opt F. unfold repeatTest. destruct (N.ltb _ _); intros [= <-]; [exists v'; auto|reflexivity].
  - intros e f out ws E. destruct value; [|discriminate]. rewrite next_done.
    intros [v [V [= <- <-]]]. rewrite (runExpr_le _ _ _ _ _ _ E _ V).
    exists (Returned v); split; reflexivity.
Qed.
End FlatStatement.

Theorem runStmt_le d owner height s : CommandLe (runStmt d owner height s).
Proof.
  revert s. induction height as [|n IH]; intro s; [intros e f out ws E; discriminate|].
  cbn [runStmt]. apply execute_le. exact IH.
Qed.

Theorem activate_le d height proc e f out ws : EnvLe e f ->
  activate d height proc e = Done (out,ws) ->
  exists other, activate d height proc f = Done (other,ws) /\ ExitLe out other.
Proof. intros E. apply runStmt_le. now apply fresh_le. Qed.

Corollary activate_fellThrough_le d height proc e f after ws : EnvLe e f ->
  activate d height proc e = Done (FellThrough after,ws) ->
  exists other, activate d height proc f = Done (FellThrough other,ws) /\ EnvLe after other.
Proof.
  intros E A. destruct (activate_le _ _ _ _ _ _ _ E A) as [[v|other] [B F]];
    [contradiction|exists other; auto].
Qed.

(** A previously bound instance slot that changes in the smaller execution
    has exactly that changed value in the larger execution. *)
Theorem activate_changed_instance_le d height proc e f after other ws ws' i old value :
  EnvLe e f ->
  activate d height proc e = Done (FellThrough after,ws) ->
  activate d height proc f = Done (FellThrough other,ws') ->
  lookup e (InstanceSlot i) = Some old ->
  lookup after (InstanceSlot i) = Some value -> value <> old ->
  ws' = ws /\ lookup f (InstanceSlot i) = Some old /\
  lookup other (InstanceSlot i) = Some value /\ value <> old.
Proof.
  intros E A B Old New Changed.
  destruct (activate_fellThrough_le _ _ _ _ _ _ _ E A) as [larger [C F]].
  rewrite B in C. injection C as <- <-. split; [reflexivity|].
  split; [now apply E|]. split; [now apply F|exact Changed].
Qed.

Lemma commitWrites_le e f ws after : EnvLe e f -> commitWrites e ws = Done after ->
  exists other, commitWrites f ws = Done other /\ EnvLe after other.
Proof.
  revert e f. induction ws as [|[a v] tail IH]; intros e f E D;
    cbn [commitWrites] in *.
  - injection D as <-. exists f; auto.
  - apply next_done in D. destruct D as [mid [S D]].
    destruct (store_le _ _ _ _ _ E S) as [nextEnv [T F]]. rewrite T.
    exact (IH _ _ F D).
Qed.

Lemma storeOutput_le e f write after : EnvLe e f -> storeOutput e write = Done after ->
  exists other, storeOutput f write = Done other /\ EnvLe after other.
Proof.
  intros E. destruct write as [[a v]|]; cbn [storeOutput].
  - now apply store_le.
  - intros [= <-]. exists f; auto.
Qed.
