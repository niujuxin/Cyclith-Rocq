From Stdlib Require Import Lia.
Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap Cyclith.Activation.Exec.Operands Cyclith.Activation.Exec.Operators Cyclith.Activation.Exec.Eval Cyclith.Activation.Exec.Address Cyclith.Activation.Exec.Deposit Cyclith.Activation.Exec.Assignment Cyclith.Activation.Exec.Control Cyclith.Activation.Exec.Statement.
Require Import Cyclith.Activation.Spec.Operands Cyclith.Activation.Spec.Operators Cyclith.Activation.Spec.Eval Cyclith.Activation.Spec.Address Cyclith.Activation.Spec.Control Cyclith.Activation.Spec.Statement Cyclith.Activation.Spec.Claims.
Require Import Cyclith.Activation.Proofs.Eval Cyclith.Activation.Proofs.Statement.

(* Refines preserves all completed results, including failures. The only
   result that may be replaced at a greater height is Exhausted. *)
Section Stability.
Context (d : TypedDesign) (owner : InstanceId) (r t : Runner)
  (H : forall f e, Refines (r f e) (t f e)).
Local Ltac chains := repeat first [assumption | apply refines_refl | apply refines_expr; exact H |
  apply refines_next; [|intro]].
Lemma target_more e x : Refines (resolveTarget d owner r e x) (resolveTarget d owner t e x).
Proof.
  induction x using LValue_mut with (P0 := fun xs =>
    Refines (resolveTargets d owner r e xs) (resolveTargets d owner t e xs));
    cbn [resolveTarget resolveTargets]; chains.
  match goal with |- Refines (runWindow _ _ _ _ ?sel) _ => destruct sel end; cbn [runWindow]; chains.
Qed.
Lemma compound_more e old ctx : Refines (runCompound d owner r e old ctx) (runCompound d owner t e old ctx).
Proof. induction ctx; cbn [runCompound]; unfold castResult,atType; chains. Qed.
Lemma issue_more e s kind : Refines (issueWrite d owner r e s kind) (issueWrite d owner t e s kind).
Proof.
  unfold issueWrite. apply refines_next; [|intro; apply refines_refl].
  destruct s as [| | |a| | | | | | |]; cbn [captureWrite]; try apply refines_refl.
  all: apply refines_next; [apply target_more|intro]; chains.
  unfold runRhs. destruct (assignment_rhs a); [apply refines_expr; exact H|apply compound_more].
Qed.
Lemma item_more e mode a ls : Refines (runItem d owner r e mode a ls) (runItem d owner t e mode a ls).
Proof.
  induction ls as [|l tail IH]; cbn [runItem]; [apply refines_refl|]. apply refines_next.
  - destruct l, mode; cbn [runLabel]; chains.
  - intros []; chains.
Qed.
Lemma choice_more e sel q xs fallback found :
  Refines (choose d owner r e sel q xs fallback found) (choose d owner t e sel q xs fallback found).
Proof.
  revert found. induction xs as [|[test s] tail IH]; intro found; cbn [choose]; [apply refines_refl|].
  apply refines_next.
  - destruct test,sel as [[m a]|]; cbn [runTest]; first [apply item_more | chains].
  - intros []; [destruct (exclusive q),found|]; auto using refines_refl.
Qed.
Definition Improves (a b : Command) := forall e, Refines (a e) (b e).
Lemma then_more a b x y : Improves a x -> Improves b y -> Improves (followedBy a b) (followedBy x y).
Proof.
  intros A B e. unfold followedBy. apply refines_next; [apply A|]. intros [[v|mid] log];
    cbn [fst snd]; [apply refines_refl|]. apply refines_next; [apply B|intro; apply refines_refl].
Qed.
Lemma loop_more (a b : Probe) x y n m j : (n <= m)%nat ->
  (forall i e, Refines (a i e) (b i e)) -> Improves x y ->
  Improves (iterate a x n j) (iterate b y m j).
Proof.
  intros L A B. revert j m L. induction n; intros j [|m] L e; try lia; cbn [iterate].
  all: apply refines_next; [apply A|intros [mid|]];
    try apply refines_refl; try solve [unfold Refines; contradiction].
  apply then_more; [exact B|apply IHn; lia].
Qed.
Context (x y : Executor) (M : forall s, Improves (x s) (y s)).
Lemma seq_more xs : Improves (runSeq x xs) (runSeq y xs).
Proof. induction xs; cbn [runSeq]; [intro; apply refines_refl|apply then_more; auto]. Qed.
Lemma branch_more sel q cs : Improves (branch d owner r x sel q cs) (branch d owner t y sel q cs).
Proof.
  intro e. unfold branch. apply refines_next; [apply choice_more|]. intros [s|]; [apply M|apply refines_refl].
Qed.
Lemma execute_more n m s : (n <= m)%nat -> Improves (execute d owner r x n s) (execute d owner t y m s).
Proof.
  intros L e. destruct s as [| |a i init|a| | | |a k init stop steps loop| | |a value]; cbn [execute].
  - apply refines_refl.
  - apply seq_more.
  - unfold declareLocal. apply refines_next; [|intro; apply refines_refl].
    apply refines_next; [apply refines_refl|]. intro decl. destruct (symbol_lifetime decl),init; chains.
  - destruct (rhsFormb a); [apply issue_more|apply refines_refl].
  - apply issue_more.
  - apply branch_more.
  - apply refines_next; [apply refines_expr; exact H|intro].
    apply refines_next; [apply refines_refl|intro; apply branch_more].
  - apply then_more; [apply seq_more|]. apply loop_more; [assumption| |apply then_more; [apply M|apply seq_more]].
    intros j env. destruct stop; cbn [forTest]; chains.
  - apply loop_more; [assumption|intros; apply refines_refl|apply M].
  - apply refines_next; [apply refines_expr; exact H|intro].
    apply refines_next; [apply refines_refl|intro]. apply loop_more; [assumption|intros; apply refines_refl|apply M].
  - destruct value; chains.
Qed.
End Stability.
Theorem execution_stable : ExecutionStable.
Proof.
  unfold ExecutionStable. intros d owner n. induction n as [|n IH]; intros [|m] s e L;
    try lia; cbn [runStmt]; try solve [intros D; contradiction].
  change (Refines (execute d owner (statementBody (runStmt d owner n)) (runStmt d owner n) n s e)
    (execute d owner (statementBody (runStmt d owner m)) (runStmt d owner m) m s e)).
  apply execute_more; [|intros z env; exact (IH m z env ltac:(lia))|lia]. intros f env. unfold statementBody.
  apply refines_next; [exact (IH m (function_body f) env ltac:(lia))|intro; apply refines_refl].
Qed.
Theorem execution_exact : ExecutionExact.
Proof.
  unfold ExecutionExact,FiniteExecution. intros d owner s e out ws. split.
  - intros [n D]. apply statement_exact in D. exists n. intros m L.
    rewrite <- (execution_stable d owner n m s e L); congruence.
  - intros [n H]. exists n. apply statement_exact,H. lia.
Qed.
Theorem execution_deterministic : ExecutionDeterministic.
Proof.
  unfold ExecutionDeterministic. intros d owner s e x xs y ys A B.
  apply execution_exact in A. apply execution_exact in B. destruct A as [n A],B as [m B].
  specialize (A (n+m)%nat ltac:(lia)). specialize (B (n+m)%nat ltac:(lia)). split; congruence.
Qed.
