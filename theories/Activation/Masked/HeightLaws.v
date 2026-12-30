From Stdlib Require Import List Lia.
Require Export Cyclith.Activation.Masked.Statement.
Require Import Cyclith.Activation.Proofs.RegionLaws.
Require Import Cyclith.Activation.Proofs.Operands.
Import ListNotations.

Section Runners.
Context (d : TypedDesign) (owner : InstanceId) (r t : Runner)
  (H : forall f e, Refines (r f e) (t f e)).
Local Ltac chains := repeat first [assumption | apply refines_refl |
  apply refines_next; [|intro]].
Lemma flatHeight_eval e x :
  Refines (evalPartial d owner r e x) (evalPartial d owner t e x).
Proof.
  induction x using Expr_mut with
    (P0 := fun xs => Refines (runArgs d owner r e xs) (runArgs d owner t e xs))
    (P1 := fun s => Refines (runWindow d owner r e s) (runWindow d owner t e s));
    cbn [evalPartial runArgs runWindow]; chains.
  all: repeat match goal with |- Refines (match ?v with _ => _ end) _ => destruct v end;
    chains.
  all: try (apply refines_invoke; exact H).
  all: apply H.
Qed.
Lemma flatHeight_demand e x :
  Refines (evalDemand d owner r e x) (evalDemand d owner t e x).
Proof. unfold evalDemand. apply refines_next; [apply flatHeight_eval|intro; apply refines_refl]. Qed.
Lemma flatHeight_window e s :
  Refines (runWindow d owner r e s) (runWindow d owner t e s).
Proof. destruct s; cbn [runWindow]; chains; apply flatHeight_eval. Qed.
Local Ltac expressions := repeat first [assumption | apply refines_refl |
  apply flatHeight_demand | apply flatHeight_window |
  apply refines_next; [|intro]].
Lemma flatHeight_target e x :
  Refines (resolvePartialTarget d owner r e x) (resolvePartialTarget d owner t e x).
Proof.
  induction x using LValue_mut with (P0 := fun xs =>
    Refines (resolvePartialTargets d owner r e xs) (resolvePartialTargets d owner t e xs));
    cbn [resolvePartialTarget resolvePartialTargets]; expressions.
Qed.
Lemma flatHeight_compound e old ctx :
  Refines (runCompound d owner r e old ctx) (runCompound d owner t e old ctx).
Proof. induction ctx; cbn [runCompound]; unfold castResult,atType; expressions. Qed.
Lemma flatHeight_capture e s :
  Refines (capturePartialWrite d owner r e s) (capturePartialWrite d owner t e s).
Proof.
  destruct s as [| | |a| | | | | | |]; cbn [capturePartialWrite]; try apply refines_refl.
  all: apply refines_next; [apply flatHeight_target|intro].
  - apply refines_next; [|intro; apply refines_refl].
    unfold runRhs. destruct (assignment_rhs a); [apply flatHeight_demand|apply flatHeight_compound].
  - expressions.
Qed.
Lemma flatHeight_issue e s kind :
  Refines (issueWrite d owner r e s kind) (issueWrite d owner t e s kind).
Proof.
  unfold issueWrite. apply refines_next; [apply flatHeight_capture|intro].
  destruct kind; expressions.
Qed.
Lemma flatHeight_item e mode a ls :
  Refines (runItem d owner r e mode a ls) (runItem d owner t e mode a ls).
Proof.
  induction ls; cbn [runItem]; [apply refines_refl|].
  apply refines_next.
  - destruct a0, mode; cbn [runLabel]; expressions.
  - intros []; expressions.
Qed.
Lemma flatHeight_choice e sel q xs fallback found :
  Refines (choosePartial d owner r e sel q xs fallback found)
    (choosePartial d owner t e sel q xs fallback found).
Proof.
  revert found. induction xs as [|[test s] tail IH]; intro found;
    cbn [choosePartial]; [apply refines_refl|].
  apply refines_next.
  - destruct test,sel as [[m a]|]; cbn [runTest]; first [apply flatHeight_item|expressions].
  - intros []; [destruct (exclusive q),found|]; auto using refines_refl.
Qed.
Definition FlatHeightImproves (a b : Command) := forall e, Refines (a e) (b e).
Lemma flatHeight_then a b x y :
  FlatHeightImproves a x -> FlatHeightImproves b y ->
  FlatHeightImproves (followedBy a b) (followedBy x y).
Proof.
  intros A B e. unfold followedBy. apply refines_next; [apply A|].
  intros [[v|mid] log]; cbn [fst snd]; [apply refines_refl|].
  apply refines_next; [apply B|intro; apply refines_refl].
Qed.
Lemma flatHeight_loop (a b : Probe) x y n m j : n <= m ->
  (forall i e, Refines (a i e) (b i e)) -> FlatHeightImproves x y ->
  FlatHeightImproves (iterate a x n j) (iterate b y m j).
Proof.
  intros L A B. revert j m L. induction n; intros j [|m] L e;
    try lia; cbn [iterate].
  all: apply refines_next; [apply A|intros [mid|]];
    try apply refines_refl; try solve [unfold Refines; contradiction].
  apply flatHeight_then; [exact B|apply IHn; lia].
Qed.
Context (x y : Executor) (M : forall s, FlatHeightImproves (x s) (y s)).
Lemma flatHeight_seq xs : FlatHeightImproves (runSeq x xs) (runSeq y xs).
Proof. induction xs; cbn [runSeq]; [intro; apply refines_refl|apply flatHeight_then; auto]. Qed.
Lemma flatHeight_branch sel q cs :
  FlatHeightImproves (branch d owner r x sel q cs) (branch d owner t y sel q cs).
Proof.
  intro e. unfold branch. apply refines_next; [apply flatHeight_choice|].
  intros [s|]; [apply M|apply refines_refl].
Qed.
Lemma flatHeight_execute n m s : n <= m ->
  FlatHeightImproves (execute d owner r x n s) (execute d owner t y m s).
Proof.
  intros L e. destruct s as [| |a i init|a| | | |a k init stop steps loop| | |a value]; cbn [execute].
  - apply refines_refl.
  - apply flatHeight_seq.
  - apply refines_next; [|intro; apply refines_refl].
    unfold declareLocal. apply refines_next; [apply refines_refl|intro decl].
    destruct (symbol_lifetime decl),init; expressions.
  - destruct (rhsFormb a); [apply flatHeight_issue|apply refines_refl].
  - apply flatHeight_issue.
  - apply flatHeight_branch.
  - apply refines_next; [apply flatHeight_demand|intro].
    apply refines_next; [apply refines_refl|intro; apply flatHeight_branch].
  - apply flatHeight_then; [apply flatHeight_seq|].
    apply flatHeight_loop; [assumption| |apply flatHeight_then; [apply M|apply flatHeight_seq]].
    intros j env. destruct stop; cbn [forTest]; expressions.
  - apply flatHeight_loop; [assumption|intros; apply refines_refl|apply M].
  - apply refines_next; [apply flatHeight_demand|intro].
    apply refines_next; [apply refines_refl|intro].
    apply flatHeight_loop; [assumption|intros; apply refines_refl|apply M].
  - destruct value; expressions.
Qed.
End Runners.

Theorem runStmtPartial_height d owner n m s e : n <= m ->
  Refines (runStmtPartial d owner n s e) (runStmtPartial d owner m s e).
Proof.
  revert m s e. induction n as [|n IH]; intros [|m] s e L;
    try lia; cbn [runStmtPartial]; try solve [unfold Refines; contradiction].
  apply flatHeight_execute; [|intros z env; apply IH; lia|lia].
  intros f env. unfold statementBody.
  apply refines_next; [apply IH; lia|intro; apply refines_refl].
Qed.
Lemma flatHeight_runner d owner n m : n <= m -> forall f e,
  Refines (statementBody (runStmtPartial d owner n) f e)
    (statementBody (runStmtPartial d owner m) f e).
Proof.
  intros L f e. unfold statementBody.
  apply refines_next; [now apply runStmtPartial_height|intro; apply refines_refl].
Qed.
Theorem runExpr_height d owner n m e x : n <= m ->
  Refines (runExpr d owner n e x) (runExpr d owner m e x).
Proof. intro L. apply flatHeight_demand. now apply flatHeight_runner. Qed.
Theorem resolveTarget_height d owner n m e x : n <= m ->
  Refines (resolveTarget d owner n e x) (resolveTarget d owner m e x).
Proof. intro L. apply flatHeight_target. now apply flatHeight_runner. Qed.
Theorem activate_height d n m p e : n <= m ->
  Refines (activate d n p e) (activate d m p e).
Proof.
  intro L. unfold activate. apply refines_next;
    [now apply runStmtPartial_height|intro; apply refines_refl].
Qed.
