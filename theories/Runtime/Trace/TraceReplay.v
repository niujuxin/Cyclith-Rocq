From Stdlib Require Import List Bool FMapPositive.
Require Import Cyclith.Activation.Spec.Rules.
Require Import Cyclith.IR.IR Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Spec.Address Cyclith.Activation.Spec.Deposit Cyclith.Activation.Spec.Statement Cyclith.Activation.Spec.Control.
Require Import Cyclith.Activation.Spec.Storage Cyclith.Activation.Spec.Operators Cyclith.Activation.Spec.Eval.
Require Import Cyclith.Activation.Spec.Trace.
Require Import Cyclith.Activation.Spec.Operands.
Require Import Cyclith.Activation.Exec.Statement.
Require Import Cyclith.Activation.Exec.Deposit.
Require Import Cyclith.Activation.Exec.Operands.
Require Import Cyclith.Activation.Proofs.Statement.
Require Import Cyclith.Activation.Proofs.Deposit.
Require Import Cyclith.Activation.Proofs.Operands.
Import ListNotations.

(* Whole instance bindings and isolated partial deposits are deliberately
   different effects. In particular, a partial deposit still reads the old
   destination when replayed in another environment. *)
Inductive StaticEffect :=
| StaticRoot : Layout -> SymbolId -> Value -> StaticEffect
| StaticPieces : list Piece -> StaticEffect.

Definition staticPiece w :=
  match slot (leaf (region w)) with InstanceSlot _ => true | LocalSlot _ => false end.

Definition projectBlocking a v : Result StaticEffect :=
  match a with
  | RootAt l (InstanceSlot i) => Done (StaticRoot l i v)
  | RootAt _ (LocalSlot _) => Done (StaticPieces [])
  | _ => take pieces <- prepare a v;
         Done (StaticPieces (filter staticPiece pieces))
  end.

Definition replayEffect e effect :=
  match effect with
  | StaticRoot l i v => store e (RootAt l (InstanceSlot i)) v
  | StaticPieces pieces => deposit e pieces
  end.

Fixpoint nbaProjection (events : Trace) : Writes :=
  match events with
  | [] => []
  | (EventBlocking,_,_) :: tail => nbaProjection tail
  | (EventNonblocking,a,v) :: tail => (a,v) :: nbaProjection tail
  end.

(* Projection is independent of the replay environment. *)
Inductive StaticReplay : Env -> Trace -> Env -> Prop :=
| ReplayNil : forall e, StaticReplay e [] e
| ReplayBlocking : forall e a v tail effect mid after,
    projectBlocking a v = Done effect ->
    replayEffect e effect = Done mid ->
    StaticReplay mid tail after ->
    StaticReplay e ((EventBlocking,a,v)::tail) after
| ReplayNonblocking : forall e a v tail after,
    StaticReplay e tail after ->
    StaticReplay e ((EventNonblocking,a,v)::tail) after.

Lemma nbaProjection_app xs ys :
  nbaProjection (xs ++ ys) = nbaProjection xs ++ nbaProjection ys.
Proof.
  induction xs as [|[[kind a] v] tail IH]; [reflexivity|].
  destruct kind; cbn; now rewrite IH.
Qed.

Lemma staticReplay_app e xs mid ys after :
  StaticReplay e xs mid -> StaticReplay mid ys after ->
  StaticReplay e (xs ++ ys) after.
Proof.
  intros H. induction H; cbn; intro T; eauto using StaticReplay.
Qed.

Lemma fresh_idempotent e : freshFrame (freshFrame e) = freshFrame e.
Proof. reflexivity. Qed.

Lemma fresh_bind_instance e i v :
  freshFrame (bind e (InstanceSlot i) v) = bind (freshFrame e) (InstanceSlot i) v.
Proof. reflexivity. Qed.

Lemma fresh_bind_local e i v : freshFrame (bind e (LocalSlot i) v) = freshFrame e.
Proof. reflexivity. Qed.

(* Successful leaf updates commute with erasing locals. Local updates vanish;
   instance updates retain their exact structural replacement. *)
Lemma writeLeaf_fresh e key x after : writeLeaf e key x = Some after ->
  match slot key with
  | InstanceSlot _ => writeLeaf (freshFrame e) key x = Some (freshFrame after)
  | LocalSlot _ => freshFrame after = freshFrame e
  end.
Proof.
  destruct key as [k path]; destruct k; unfold writeLeaf; cbn [slot positions lookup freshFrame own];
    destruct (PositiveMap.find _ _) as [v|]; try discriminate;
    destruct (replaceLeaf path x v) as [z|]; cbn [option_map]; try discriminate;
    intro D; inversion D; subst; reflexivity.
Qed.

Lemma depositOne_fresh e w after : depositOne e w = Done after ->
  if staticPiece w then
    depositOne (freshFrame e) w = Done (freshFrame after)
  else freshFrame after = freshFrame e.
Proof.
  rewrite deposited. intros [x [R [W [L [H D]]]]].
  unfold staticPiece. destruct (slot (leaf (region w))) eqn:K.
  - apply deposited. exists x. repeat split; try assumption.
    + unfold readLeaf in *. rewrite K in *. exact R.
    + pose proof (writeLeaf_fresh _ _ _ _ D) as F. now rewrite K in F.
  - pose proof (writeLeaf_fresh _ _ _ _ D) as F. now rewrite K in F.
Qed.

Lemma deposit_fresh e pieces after : deposit e pieces = Done after ->
  deposit (freshFrame e) (filter staticPiece pieces) = Done (freshFrame after).
Proof.
  revert e. induction pieces as [|w tail IH]; intros e D; cbn [deposit] in D.
  - injection D as <-. reflexivity.
  - apply next_done in D. destruct D as [mid [D T]].
    pose proof (depositOne_fresh _ _ _ D) as F.
    cbn [filter]. destruct (staticPiece w).
    + cbn [deposit]. rewrite F. cbn [next]. now apply IH.
    + rewrite <- F. now apply IH.
Qed.

Theorem stores_static_projection e a v after : Stores e a v after ->
  exists effect, projectBlocking a v = Done effect /\
    replayEffect (freshFrame e) effect = Done (freshFrame after).
Proof.
  intro S. pose proof (proj2 (store_exact _ _ _ _) S) as D.
  destruct a as [l [i|i]|l base window|l parts].
  - exists (StaticRoot l i v). split; [reflexivity|].
    destruct S as [F ->]. cbn [replayEffect store].
    rewrite (proj2 (checked_done _ _ _) (conj eq_refl F)). reflexivity.
  - destruct S as [_ ->]. exists (StaticPieces []). split; reflexivity.
  - cbn [store] in D. apply next_done in D. destruct D as [pieces [P D]].
    exists (StaticPieces (filter staticPiece pieces)). unfold projectBlocking.
    rewrite P. split; [reflexivity|]. now apply deposit_fresh.
  - cbn [store] in D. apply next_done in D. destruct D as [pieces [P D]].
    exists (StaticPieces (filter staticPiece pieces)). unfold projectBlocking.
    rewrite P. split; [reflexivity|]. now apply deposit_fresh.
Qed.

Lemma declares_fresh d owner body e i init after :
  Declares d owner body e i init after -> freshFrame after = freshFrame e.
Proof.
  intros [s [_ D]]. destruct (symbol_lifetime s), init; cbn in D;
    try contradiction; try (subst; reflexivity).
  destruct D as [v [_ ->]]. reflexivity.
Qed.

Lemma visit_fresh d dims j e after :
  visit d dims j e = Some after -> freshFrame after = freshFrame e.
Proof.
  revert j e. induction dims as [|dim tail IH]; intros j e; cbn [visit].
  - intros [= <-]. reflexivity.
  - destruct (iterator_symbol dim); [|apply IH].
    destruct (table_lookup _ _ _) as [decl|]; [|discriminate].
    destruct (packedAtb _ _) as [p|]; [|discriminate].
    intro V. exact (IH _ _ V).
Qed.

Definition ReplayExit e events out :=
  match out with
  | FellThrough after => StaticReplay (freshFrame e) events (freshFrame after)
  | Returned _ => exists after, StaticReplay (freshFrame e) events after
  end.
Definition Replays (action : TracedAction) := forall e out ws events,
  action e out ws events -> nbaProjection events = ws /\ ReplayExit e events out.

Lemma replays_skip : Replays TracedSkip.
Proof.
  intros e out ws events [[-> ->] ->]. split; [reflexivity|constructor].
Qed.

Lemma replayExit_start e f events out : freshFrame e = freshFrame f ->
  ReplayExit e events out -> ReplayExit f events out.
Proof. unfold ReplayExit. intro E. destruct out; now rewrite E. Qed.

Lemma replays_then a b : Replays a -> Replays b -> Replays (TracedThen a b).
Proof.
  intros A B e out ws events [first [prefix [before [F T]]]].
  destruct (A _ _ _ _ F) as [N R]. destruct first as [v|mid].
  - destruct T as [-> [-> ->]]. split; assumption.
  - destruct T as [rest [after [T [-> ->]]]].
    destruct (B _ _ _ _ T) as [M S]. split.
    + rewrite nbaProjection_app,N,M. reflexivity.
    + destruct out; cbn [ReplayExit] in *.
      * destruct S as [last S]. exists last. eapply staticReplay_app; eauto.
      * eapply staticReplay_app; eauto.
Qed.

Lemma replays_seq step : (forall s, Replays (step s)) -> forall xs,
  Replays (TracedExecutesSeq step xs).
Proof.
  intros H xs. induction xs; cbn [TracedExecutesSeq];
    [apply replays_skip|apply replays_then; auto].
Qed.

Definition TestPreserves (test : TestAt) := forall j e start,
  test j e (Some start) -> freshFrame start = freshFrame e.

Lemma replays_iterates test iteration : TestPreserves test -> Replays iteration ->
  forall n j, Replays (TracedIterates test iteration n j).
Proof.
  intros P A n. induction n as [|n IH]; intros j e out ws events [next [T R]];
    destruct next as [start|]; try contradiction.
  - exact (replays_skip _ _ _ _ R).
  - destruct (replays_then _ _ A (IH _) _ _ _ _ R) as [N S].
    split; [exact N|]. eapply replayExit_start; [exact (P j e start T)|exact S].
  - exact (replays_skip _ _ _ _ R).
Qed.

Lemma forTest_preserves d owner body stop : TestPreserves (ForTest d owner body stop).
Proof.
  intros j e start T. destruct stop; cbn [ForTest] in T.
  - destruct T as [a [_ T]]. destruct (nonzero a); inversion T; reflexivity.
  - inversion T. reflexivity.
Qed.
Lemma eachTest_preserves d dims : TestPreserves (EachTest d dims).
Proof.
  intros j e start T. unfold EachTest in T. destruct (N.ltb _ _) in T.
  - destruct T as [mid [V [= <-]]]. eapply visit_fresh; eauto.
  - discriminate.
Qed.
Lemma repeatTest_preserves count : TestPreserves (RepeatTest count).
Proof.
  intros j e start T. unfold RepeatTest in T.
  destruct (N.ltb _ _) in T; inversion T; reflexivity.
Qed.

Lemma replays_issues d owner body s kind :
  Replays (fun e out ws events => TracedIssues d owner body e s kind out ws events).
Proof.
  intros e out ws events [a [v [_ T]]]. destruct kind.
  - destruct T as [after [S [-> [-> ->]]]]. split; [reflexivity|].
    destruct (stores_static_projection _ _ _ _ S) as [effect [P R]].
    eapply ReplayBlocking; eauto using StaticReplay.
  - destruct T as [-> [-> ->]]. split; [reflexivity|].
    apply ReplayNonblocking, ReplayNil.
Qed.

Lemma replays_branch d owner body step : (forall s, Replays (step s)) ->
  forall sel q cs, Replays (TracedBranch d owner body step sel q cs).
Proof.
  intros H sel q cs e out ws events [selected [_ T]].
  destruct selected; [eapply H|eapply replays_skip]; eauto.
Qed.

Lemma replays_executes d owner body step : (forall s, Replays (step s)) ->
  forall n s, Replays (TracedExecutes d owner body step n s).
Proof.
  intros H n s. destruct s as [| |ann i init|a| |ann q x y no|
    ann mode q x arms|ann k init stop steps loop|ann k x dims loop|
    ann x loop|ann value]; unfold TracedExecutes.
  - apply replays_skip.
  - apply replays_seq; exact H.
  - intros e out ws events [after [D T]].
    destruct (replays_skip _ _ _ _ T) as [N R]. split; [exact N|].
    eapply replayExit_start; [eapply declares_fresh; exact D|exact R].
  - intros e out ws events [_ T]. eapply replays_issues; eauto.
  - apply replays_issues.
  - apply replays_branch; exact H.
  - intros e out ws events [a [_ T]]. eapply replays_branch; eauto.
  - apply replays_then; [apply replays_seq; exact H|].
    apply replays_iterates; [apply forTest_preserves|].
    apply replays_then; [apply H|apply replays_seq; exact H].
  - apply replays_iterates; [apply eachTest_preserves|apply H].
  - intros e out ws events [a [p [_ [_ T]]]].
    eapply replays_iterates; [apply repeatTest_preserves|apply H|exact T].
  - destruct value as [x|]; [|intros e out ws events F; contradiction].
    intros e out ws events [v [_ [-> [-> ->]]]].
    split; [reflexivity|]. exists (freshFrame e). constructor.
Qed.

Theorem traced_derives_replay d owner h : forall s,
  Replays (TracedDerives d owner h s).
Proof.
  induction h as [|n IH]; intro s.
  - intros e out ws events F. contradiction.
  - cbn [TracedDerives]. apply replays_executes. exact IH.
Qed.

Theorem traced_activation_replay d h p e after ws events :
  TracedActivation d h p e (FellThrough after) ws events ->
  nbaProjection events = ws /\
  StaticReplay (freshFrame e) events (freshFrame after).
Proof.
  intro T. destruct (traced_derives_replay _ _ _ _ _ _ _ _ T) as [N R].
  split; [exact N|]. cbn [ReplayExit] in R. now rewrite fresh_idempotent in R.
Qed.

(* A full-event replay can use another instance store, but must supply the
   actual automatic frame at every issue point. This relation makes that
   obligation explicit rather than pretending that erasing locals commutes
   with mixed concatenations. The supplied frame may change between events
   (declarations and foreach visits are not write events). *)
Inductive FramedReplay : Env -> list Env -> Trace -> Env -> Prop :=
| FramedNil : forall e, FramedReplay e [] [] e
| FramedBlocking : forall e frame a v tail frames mid after,
    store (Build_Env (own e) (locals frame)) a v = Done mid ->
    FramedReplay mid frames tail after ->
    FramedReplay e (frame::frames) ((EventBlocking,a,v)::tail) after
| FramedNonblocking : forall e frame a v tail frames after,
    FramedReplay (Build_Env (own e) (locals frame)) frames tail after ->
    FramedReplay e (frame::frames) ((EventNonblocking,a,v)::tail) after.

(* Pair each original issue frame with a frame in the other execution.
   Equality here concerns locals only, not instance storage. *)
Definition SameIssueLocals (original other : list Env) :=
  Forall2 (fun e f => locals e = locals f) original other.

Theorem framedReplay_same_issue_locals e frames events after :
  FramedReplay e frames events after -> forall other,
  SameIssueLocals frames other -> FramedReplay e other events after.
Proof.
  intro R. induction R; intros other L; inversion L; subst.
  - constructor.
  - eapply FramedBlocking.
    + match goal with H : locals frame = locals ?f |- _ => rewrite <- H end.
      exact H.
    + apply IHR. assumption.
  - apply FramedNonblocking.
    match goal with H : locals frame = locals ?f |- _ => rewrite <- H end.
    apply IHR. assumption.
Qed.

Fixpoint replayStaticTrace e (events : Trace) : Result Env :=
  match events with
  | [] => Done e
  | (EventBlocking,a,v)::tail =>
      take effect <- projectBlocking a v;
      take mid <- replayEffect e effect;
      replayStaticTrace mid tail
  | (EventNonblocking,_,_)::tail => replayStaticTrace e tail
  end.

Theorem staticReplay_exact e events after :
  StaticReplay e events after <-> replayStaticTrace e events = Done after.
Proof.
  split.
  - intro R. induction R; cbn [replayStaticTrace];
      try reflexivity; try assumption.
    rewrite H. cbn [next]. rewrite H0. exact IHR.
  - revert e. induction events as [|[[kind a] v] tail IH]; intros e R.
    + injection R as <-. constructor.
    + destruct kind; cbn [replayStaticTrace] in R.
      * apply next_done in R. destruct R as [effect [P R]].
        apply next_done in R. destruct R as [mid [D R]].
        eapply ReplayBlocking; eauto.
      * apply ReplayNonblocking. now apply IH.
Qed.

Corollary traced_activation_replay_exact d h p e after ws events :
  TracedActivation d h p e (FellThrough after) ws events ->
  replayStaticTrace (freshFrame e) events = Done (freshFrame after) /\
  nbaProjection events = ws.
Proof.
  intro T. destruct (traced_activation_replay _ _ _ _ _ _ _ T) as [N R].
  split; [now apply staticReplay_exact|exact N].
Qed.
