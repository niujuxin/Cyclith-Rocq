From Stdlib Require Import Lia FMapPositive.
Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap Cyclith.Activation.Exec.Operands Cyclith.Activation.Exec.Operators Cyclith.Activation.Exec.Eval Cyclith.Activation.Exec.Address Cyclith.Activation.Exec.Deposit Cyclith.Activation.Exec.Assignment Cyclith.Activation.Exec.Control Cyclith.Activation.Exec.Statement.
Require Import Cyclith.Activation.Spec.Storage Cyclith.Activation.Spec.Operands Cyclith.Activation.Spec.Operators Cyclith.Activation.Spec.Eval Cyclith.Activation.Spec.Address Cyclith.Activation.Spec.Deposit Cyclith.Activation.Spec.Assignment Cyclith.Activation.Spec.Control Cyclith.Activation.Spec.Statement Cyclith.Activation.Spec.Claims.
Require Import Cyclith.Activation.Proofs.BitLaws Cyclith.Activation.Proofs.StorageLaws Cyclith.Activation.Proofs.Operands Cyclith.Activation.Proofs.Eval Cyclith.Activation.Proofs.Address Cyclith.Activation.Proofs.Deposit Cyclith.Activation.Proofs.Assignment Cyclith.Activation.Proofs.Control.
Import ListNotations.
Local Open Scope Z_scope.

Lemma replacement_exact e w after : depositOne e w = Done after <-> Replaces e w after.
Proof.
  rewrite deposited. unfold Replaces,bitLimit. cbn zeta. split.
  - intros [x [X [W [L [H A]]]]]. exists x, (insertBits x (startBit (region w)) (payload w)).
    repeat split; try assumption; try reflexivity. intros i B.
    rewrite <- W. apply insert_lanes; lia.
  - intros [x [z [X [W [L [H [E [B A]]]]]]]]. exists x.
    assert (T : z = insertBits x (startBit (region w)) (payload w)).
    { destruct x as [n x], z as [m z]. cbn [szWidth szValue] in E,B,H. subst m.
      unfold insertBits. cbn [szWidth szValue]. f_equal. apply lane_ext; [lia|].
      intros i I. specialize (B i I). rewrite B, <- W.
      symmetry. exact (insert_lanes (Build_SzBits n x) (startBit (region w)) (payload w) i L ltac:(cbn [szWidth]; lia) I). }
    subst z. auto.
Qed.
Lemma deposits_exact e ws after : deposit e ws = Done after <-> Deposits e ws after.
Proof.
  revert e. induction ws as [|w tail IH]; intro e; cbn [deposit Deposits]; [apply done_eq|].
  rewrite next_done. apply ex_iff_morphism. intro mid. now rewrite replacement_exact,IH.
Qed.
Theorem store_exact : StoreExact.
Proof.
  unfold StoreExact,Stores. intros e a v after. destruct a; cbn [store]; rewrite next_done.
  - split.
    + intros [x [C E]]. rewrite checked_done in C. destruct C as [-> F]. now rewrite done_eq in E.
    + intros [F ->]. exists v. rewrite checked_done. auto.
  - apply ex_iff_morphism. intro ws. now rewrite (placement_exact _ _ _),deposits_exact.
  - apply ex_iff_morphism. intro ws. now rewrite (placement_exact _ _ _),deposits_exact.
Qed.
Theorem commit_exact : CommitExact.
Proof.
  unfold CommitExact. intros e ws after. revert e. induction ws as [|[a v] rest IH]; intro e;
    cbn [commitWrites Commits]; [apply done_eq|].
  rewrite next_done. apply ex_iff_morphism. intro mid. now rewrite (store_exact _ _ _ _),IH.
Qed.
Theorem commit_append : CommitAppend.
Proof.
  unfold CommitAppend. intros e first rest. revert e. induction first as [|[a v] tail IH]; intro e;
    cbn [app commitWrites next]; [reflexivity|]. destruct (store e a v); [apply IH|..]; reflexivity.
Qed.
Theorem local_fresh : LocalFresh.
Proof.
  unfold LocalFresh. intros e i. split; [apply PositiveMap.grs|].
  intros [j|j] D; [reflexivity|]. apply PositiveMap.gro. intro E. apply symbolKey_inj in E. congruence.
Qed.

Section Exact.
Context (d : TypedDesign) (owner : InstanceId) (R : Body) (run : Runner)
  (H : forall f env result, run f env = Done result <-> R f env result).
Lemma declare_exact e i init after :
  declareLocal d owner run e i init = Done after <-> Declares d owner R e i init after.
Proof.
  unfold declareLocal,Declares. rewrite next_done. apply ex_iff_morphism. intro s.
  rewrite require_done. apply same_left. destruct (symbol_lifetime s),init as [x|];
    try apply done_eq; [split; [discriminate|contradiction]|].
  rewrite next_done. apply ex_iff_morphism. intro v. now rewrite (expression_exact _ _ _ _ _ _ _ H),done_eq.
Qed.
Lemma done_pair (x y : Exit) (xs ys : Writes) :
  Done (x,xs) = Done (y,ys) <-> y = x /\ ys = xs.
Proof. split; [intros [= -> ->]|intros [-> ->]]; auto. Qed.
Lemma issue_exact e s kind out ws : (match s with SAssign a => RhsForm a | _ => True end) ->
  (issueWrite d owner run e s kind = Done (out,ws) <-> Issues d owner R e s kind out ws).
Proof.
  intro W. pose proof (fun a v => capture_form d owner R run e s a v H W) as C.
  unfold issueWrite,Issues. rewrite next_done. split.
  - intros [[a v] [F E]]. exists a,v. rewrite <- C. split; [exact F|].
    destruct kind; cbn [fst snd] in E; [|now apply done_pair].
    apply next_done in E. destruct E as [after [A B]]. exists after.
    now rewrite <- (store_exact _ _ _ _), <- done_pair.
  - intros [a [v [F E]]]. exists (a,v). rewrite C. split; [exact F|].
    destruct kind; cbn [fst snd]; [|now apply done_pair].
    destruct E as [after [A B]]. apply next_done. exists after. now rewrite (store_exact _ _ _ _),done_pair.
Qed.
Lemma form_complete a : RhsForm a -> rhsFormb a = true.
Proof.
  unfold RhsForm,rhsFormb. destruct (assignment_rhs a) as [|ctx]; [auto|].
  intros [-> [O ->]]. destruct (type_id_eq_dec _ _); [|contradiction].
  unfold CompoundOp in O. destruct (fst (operation ctx)); try reflexivity; simpl in O; intuition discriminate.
Qed.
Definition Models (cmd : Command) (act : Action) := forall e out ws, cmd e = Done (out,ws) <-> act e out ws.
Lemma skip_exact : Models skip Skip.
Proof. intros e out ws. apply done_pair. Qed.
Lemma then_exact a b x y : Models a x -> Models b y -> Models (followedBy a b) (Then x y).
Proof.
  intros A B e out ws. unfold followedBy,Then. rewrite next_done. split.
  - intros [[first prefix] [F E]]. exists first,prefix. rewrite <- (A _ _ _). split; [exact F|].
    destruct first as [v|mid]; cbn [fst snd] in E; [now apply done_pair|].
    apply next_done in E. destruct E as [[last rest] [C [= <- <-]]]. exists rest. now rewrite <- (B _ _ _).
  - intros [first [prefix [F E]]]. exists (first,prefix). rewrite (A _ _ _). split; [exact F|].
    destruct first as [v|mid]; cbn [fst snd]; [now apply done_pair|].
    destruct E as [rest [C ->]]. apply next_done. exists (out,rest). now rewrite (B _ _ _).
Qed.
Lemma loop_exact test spec a x n j :
  (forall i e next, test i e = Done next <-> spec i e next) -> Models a x ->
  Models (iterate test a n j) (Iterates spec x n j).
Proof.
  intros T A. revert j. induction n as [|n IH]; intros j e out ws; cbn [iterate Iterates];
    rewrite next_done; apply ex_iff_morphism; intros [start|]; rewrite T; apply same_left;
    try apply skip_exact.
  - split; [discriminate|contradiction].
  - apply then_exact; auto.
Qed.
Context (step : Executor) (spec : Step) (M : forall s, Models (step s) (spec s)).
Lemma seq_exact xs : Models (runSeq step xs) (ExecutesSeq spec xs).
Proof. induction xs; cbn [runSeq ExecutesSeq]; [apply skip_exact|apply then_exact; auto]. Qed.
Lemma repeat_exact count n loop : Models (iterate (repeatTest count) (step loop) n 0%N)
  (Iterates (RepeatTest count) (spec loop) n 0%N).
Proof. apply loop_exact; [intros; apply done_eq|apply M]. Qed.
Lemma branch_exact sel q cs : Models (branch d owner run step sel q cs) (Branch d owner R spec sel q cs).
Proof.
  intros e out ws. unfold branch,Branch. rewrite next_done. apply ex_iff_morphism.
  intros [s|]; rewrite (choose_exact d owner R run H); apply same_left; [apply M|apply skip_exact].
Qed.
Lemma execute_exact n s : Models (execute d owner run step n s) (Executes d owner R spec n s).
Proof.
  intros e out ws. destruct s as [ann|ann k name xs|ann i init|a|ann l op form cv|ann q x y no|
    ann mode q x arms|ann k init stop steps loop|ann k x dims loop|ann x loop|ann x]; cbn [execute Executes].
  - apply skip_exact.
  - apply seq_exact.
  - rewrite next_done. apply ex_iff_morphism. intro mid. rewrite declare_exact. apply same_left,skip_exact.
  - destruct (rhsFormb a) eqn:B.
    + apply rhsFormb_sound in B. rewrite issue_exact by exact B. tauto.
    + split; [discriminate|intros [W _]; apply form_complete in W; congruence].
  - apply issue_exact. exact I.
  - apply branch_exact.
  - rewrite packed_next. apply ex_iff_morphism. intro a.
    rewrite (expression_exact _ _ _ _ _ _ _ H). apply same_left,branch_exact.
  - apply then_exact; [apply seq_exact|]. apply loop_exact; [|apply then_exact; [apply M|apply seq_exact]].
    intros j env z. destruct stop; cbn [forTest ForTest]; [|apply done_eq].
    rewrite packed_next. apply ex_iff_morphism. intro a. now rewrite (expression_exact _ _ _ _ _ _ _ H),done_eq.
  - apply loop_exact; [|apply M]. intros j env z. unfold eachTest,EachTest.
    destruct (N.ltb _ _); [|apply done_eq]. rewrite next_done. apply ex_iff_morphism.
    intro a. now rewrite require_done,done_eq.
  - rewrite next_done. split.
    + intros [[a|vs] [A B]]; [|discriminate]. apply next_done in B. destruct B as [count [C L]].
      unfold asIndex in C. destruct (packedAtb _ _) as [q|] eqn:Q; [|discriminate].
      injection C as <-. exists a,q. rewrite <- (expression_exact _ _ _ _ _ _ _ H).
      split; [exact A|]. split; [reflexivity|].
      eapply (proj1 (repeat_exact (Z.to_N (integer q a)) n loop e out ws)); exact L.
    + intros [a [q [A [Q L]]]]. exists (VBits a). rewrite (expression_exact _ _ _ _ _ _ _ H).
      split; [exact A|]. apply next_done. exists (integer q a). split; [unfold asIndex; now rewrite Q|].
      apply (proj2 (repeat_exact (Z.to_N (integer q a)) n loop e out ws)). exact L.
  - destruct x; [|split; [discriminate|contradiction]]. rewrite next_done.
    apply ex_iff_morphism. intro v. now rewrite (expression_exact _ _ _ _ _ _ _ H),done_pair.
Qed.
End Exact.
Lemma body_exact step spec : (forall s, Models (step s) (spec s)) -> forall f e out,
  statementBody step f e = Done out <-> FunctionStep spec f e out.
Proof.
  intros M fn e out. unfold statementBody,FunctionStep. rewrite next_done, <- (M _ _ _ _). split.
  - intros [[x [|w rest]] [A B]]; [now injection B as ->|discriminate].
  - intro A. exists (out,[]). auto.
Qed.
Theorem statement_exact : StatementExact.
Proof.
  unfold StatementExact. intros d owner h. induction h as [|n IH]; intros s e out ws.
  - split; [discriminate|contradiction].
  - cbn [runStmt Derives]. apply execute_exact; [apply body_exact|]; exact IH.
Qed.
Theorem sequence_exact : SequenceExact.
Proof. unfold SequenceExact. intros. apply seq_exact. intros s env x log. apply statement_exact. Qed.
Theorem function_exact : FunctionExact.
Proof. unfold FunctionExact. intros. apply body_exact. intros s env x log. apply statement_exact. Qed.

Lemma coverage_dec (pieces : list Piece) key i :
  (exists w, In w pieces /\ Covers (region w) key i) \/
  (forall w, In w pieces -> ~ Covers (region w) key i).
Proof.
  induction pieces as [|h tail IH]; [right; intros w []|].
  destruct IH as [[w [I C]]|N]; [left; exists w; split; [now right|assumption]|].
  assert (D : Covers (region h) key i \/ ~ Covers (region h) key i).
  { unfold Covers. rewrite <- same_leaf. destruct (sameLeaf _ _),
      (Z_le_dec (startBit (region h)) i), (Z_lt_dec i (bitLimit (region h))); intuition lia. }
  destruct D as [C|F].
  - left. exists h. split; [now left|assumption].
  - right. intros w [<-|I]; [assumption|now apply N].
Qed.
Lemma lane_update_exact e a v after key i : store e a v = Done after -> forall b,
  LaneUpdate a v key i (readLane e key i) b <-> b = readLane after key i.
Proof.
  intro S. pose proof (store_effect _ _ _ _ S) as E. intro b.
  destruct a as [l k|l base u|l aa]; cbn [LaneUpdate Stored] in *.
  1: { destruct E as [_ [A B]]. unfold readLane,readLeaf.
    destruct (sameSlot k (slot key)) eqn:K.
    + assert (D : k = slot key).
      { destruct k, (slot key); cbn [sameSlot] in K; try discriminate;
          destruct (symbol_id_eq_dec _ _); congruence. }
      rewrite D in *. now rewrite A,lookup_bind.
    + rewrite B; [tauto|]. intro D. rewrite D in K. destruct (slot key); cbn [sameSlot] in K;
        destruct (symbol_id_eq_dec _ _); congruence. }
  all: destruct E as [pieces [A [Hit Keep]]]; split.
  1,3: intros [other [P M]]; apply placement_exact in A; apply placement_exact in P;
    rewrite A in P; injection P as <-; destruct M as [[w [I [C ->]]]|[N ->]];
    [symmetry; now apply (Hit w)|symmetry; now apply Keep].
  all: intros ->; exists pieces; split; [exact A|];
    destruct (coverage_dec pieces key i) as [[w [I C]]|N];
    [left; exists w; split; [exact I|]; split; [exact C|now apply Hit]|right; auto].
Qed.
Theorem commit_last : CommitLast.
Proof.
  unfold CommitLast. intros e ws after key i. revert e. induction ws as [|[a v] tail IH];
    intros e S b; cbn [commitWrites LastLane] in *; [now injection S as <-|].
  apply next_done in S. destruct S as [mid [A B]]. split.
  - intros [x [X L]]. apply (lane_update_exact _ _ _ _ _ _ A) in X. subst x. now apply (IH mid B).
  - intro E. exists (readLane mid key i). now rewrite (lane_update_exact _ _ _ _ _ _ A), (IH mid B).
Qed.

Theorem commit_fits : CommitFits.
Proof.
  unfold CommitFits. intros d owner e ws after F W. revert e F. induction W as [|[a v] tail A T IH];
    intros e F C; cbn [commitWrites] in C; [now injection C as <-|].
  apply next_done in C. destruct C as [mid [S B]]. apply (IH mid); [|exact B].
  destruct a as [l k| |]; cbn [store] in S; apply next_done in S; destruct S as [x [X Y]].
  - apply checked_done in X. injection Y as <-. exact (bind_fits _ _ _ _ _ _ F A (proj2 X)).
  - eapply deposit_fits; eauto.
  - eapply deposit_fits; eauto.
Qed.
