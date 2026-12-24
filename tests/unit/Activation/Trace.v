Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.Value.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Spec.Operands.
Require Import Cyclith.Activation.Spec.Statement.
Require Import Cyclith.Activation.Spec.Trace.
Require Import Cyclith.Activation.Proofs.Trace.
Require Import CyclithTests.Activation.Statement.
Require Import CyclithTests.Activation.Address.
Require Import CyclithTests.Activation.Assignment.
Require Import CyclithTests.Check.Expr.
Require Import CyclithTests.IR.Structure.
Require Import CyclithTests.Check.Stmt.
Require Import CyclithTests.Check.Assignment.
Import ListNotations.

(* Exact projection must retain the native bound, dynamic loop log, blocking
   visibility and returned exit, including a return that skips a for-step. *)
Example loop_has_exact_trace : exists events,
  TracedDerives control pass_owner 4 recordLoop (wordEnv 0 3)
    (FellThrough (wordEnv 0 0))
    [(wordAddress,val 4 3);(wordAddress,val 4 2);(wordAddress,val 4 1)] events.
Proof.
  apply traced_derives_exact.
  apply Cyclith.Activation.Proofs.Statement.statement_exact.
  exact dynamic_order.
Qed.

Example return_discards_continuation_trace events :
  TracedThen
    (fun e out ws trace => out = Returned (val 1 0) /\ ws = [] /\ trace = [])
    (fun _ _ _ _ => False)
    emptyEnv (Returned (val 1 0)) [] events -> events = [].
Proof.
  intros [first [prefix [before [[-> [-> ->]] H]]]]. exact (proj2 (proj2 H)).
Qed.

Example return_has_exact_trace : exists events,
  TracedDerives control pass_owner 3 exitLoop (wordEnv 0 5)
    (Returned (val 1 0)) [] events.
Proof.
  apply traced_derives_exact.
  apply Cyclith.Activation.Proofs.Statement.statement_exact.
  exact (proj1 propagation).
Qed.

Example traced_height_is_not_erased : forall events,
  ~ TracedDerives control pass_owner 2 exitLoop (wordEnv 0 5)
    (Returned (val 1 0)) [] events.
Proof.
  intros events H. assert (D : Derives control pass_owner 2 exitLoop
    (wordEnv 0 5) (Returned (val 1 0)) []).
  { apply traced_derives_exact. eauto. }
  apply Cyclith.Activation.Proofs.Statement.statement_exact in D.
  discriminate.
Qed.
