From Stdlib Require Import List Lia.
Require Import Cyclith.Activation.Spec.Operators.
Require Import Cyclith.Runtime.Comb.DriverSemantics.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Activation.Exec.Operands
  Cyclith.Activation.Exec.Eval
  Cyclith.Activation.Exec.Address.
Require Import Cyclith.Activation.Spec.Eval
  Cyclith.Activation.Spec.Statement.
Require Import Cyclith.Activation.Proofs.Eval
  Cyclith.Activation.Proofs.Statement.

Lemma eval_body_inclusion d owner (R S : Body) :
  (forall f env out, R f env out -> S f env out) ->
  forall env x v, Eval d owner R env x v -> Eval d owner S env x v.
Proof.
  intros H env x.
  induction x as [a c|a i|a cv x X|a op x X|a op x X y Y|a c C x X y Y|
    a xs A|a n x X|a x X s W|a x X fi|a fn xs A|a op x X|a form pl xs A|
    |x X xs A|x X|r|x X n|x X n] using Expr_mut with
    (P0 := fun xs => forall vs, ArgumentsEval d owner R env xs vs ->
      ArgumentsEval d owner S env xs vs)
    (P1 := fun s => forall w, WindowEval d owner R env s w ->
      WindowEval d owner S env s w);
    intro v; cbn [Eval ArgumentsEval WindowEval];
    fold (Eval d owner R env) (Eval d owner S env)
      (ArgumentsEval d owner R env) (ArgumentsEval d owner S env)
      (WindowEval d owner R env) (WindowEval d owner S env).
  14,17: exact (fun E => E).
  14: { intros [z [vs [E [F ->]]]]. exists z,vs. auto. }
  14-16: intros [z [p [E [P V]]]]; exists z,p; auto.
  all: intros [l [L [F E]]]; exists l; split; [exact L|];
    split; [exact F|].
  - exact E.
  - exact E.
  - destruct E as [z [E V]]. exists z. auto.
  - destruct E as [z [E V]]. exists z. auto.
  - destruct E as [z [E V]]. exists z. split; [now apply X|].
    destruct (short op z); [exact V|].
    destruct V as [p [b [w [P [B V]]]]]. exists p,b,w. auto.
  - destruct E as [z [E V]]. exists z. split; [now apply C|].
    destruct (nonzero z); auto.
  - destruct E as [vs [z [E V]]]. exists vs,z. auto.
  - destruct E as [z [w [E V]]]. exists z,w. auto.
  - destruct E as [z [w [E [V T]]]]. exists z,w. auto.
  - destruct E as [z [E V]]. exists z. auto.
  - destruct E as [vs [E [f [out [T [Life [N [B V]]]]]]]].
    exists vs. split; [now apply A|]. exists f,out. auto 7.
  - destruct E as [z [E V]]. exists z. auto.
  - destruct E as [vs [E V]]. exists vs. auto.
Qed.

Lemma returnTree_derives d owner n : forall f env out,
  ReturnTree d owner n f env out ->
  FunctionStep (Derives d owner n) f env out.
Proof.
  induction n as [|n IH]; intros f env out E; [contradiction|].
  destruct E as [ann [x [v [B [E ->]]]]].
  unfold FunctionStep. cbn [Derives]. rewrite B. cbn [Executes].
  exists v. split; [|split; reflexivity].
  eapply eval_body_inclusion; [exact IH|exact E].
Qed.

Theorem finiteEval_nativeExpression d owner env x v :
  FiniteEval d owner env x v -> NativeExpression d owner env x v.
Proof.
  intros [n E]. exists n.
  eapply eval_body_inclusion.
  - intros f e out R. eapply returnTree_derives; exact R.
  - exact E.
Qed.

Theorem finiteEval_nativeExpression_unique d owner env x v w :
  FiniteEval d owner env x v -> NativeExpression d owner env x w -> v = w.
Proof.
  intros F N. apply finiteEval_nativeExpression in F.
  apply nativeExpression_eventually in F,N.
  destruct F as [h F],N as [k N].
  specialize (F (h+k) ltac:(lia)). specialize (N (h+k) ltac:(lia)). congruence.
Qed.
