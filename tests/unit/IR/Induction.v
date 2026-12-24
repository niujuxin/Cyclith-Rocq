Require Import CyclithTests.IR.Structure.
Local Open Scope nat_scope.
Require Import Cyclith.IR.IR.
From Stdlib Require Import Lia.

(* Structural traversals, not expression evaluation or target capture. *)
Fixpoint expr_size (e : Expr) : nat :=
  match e with
  | EConstant _ _ | ERead _ _ => 1
  | EConvert _ _ e | EUnary _ _ e | EReplicate _ _ e
  | EMember _ e _ | EBuiltinValue _ _ e => S (expr_size e)
  | EBinary _ _ l r => S (expr_size l + expr_size r)
  | EConditional _ c l r => S (expr_size c + expr_size l + expr_size r)
  | EConcat _ es | ECall _ _ es | EAggregate _ _ _ es => S (exprs_size es)
  | ESelect _ e s => S (expr_size e + selection_size s)
  end
with exprs_size (es : ExprSeq) : nat :=
  match es with ENil => 0 | ECons e es => expr_size e + exprs_size es end
with selection_size (s : Selection) : nat :=
  match s with
  | ElementIndex e | IndexedPartUp e _ | IndexedPartDown e _ => S (expr_size e)
  | FixedPart _ => 1
  end.
Lemma expr_sizes_positive :
  (forall e, 0 < expr_size e) /\ (forall es, 0 <= exprs_size es) /\
  (forall s, 0 < selection_size s).
Proof. apply Expr_all_ind; intros; cbn; lia. Qed.

Fixpoint target_leaves (t : LValue) : nat :=
  match t with LSymbol _ _ => 1 | LSelect _ t _ | LMember _ t _ => target_leaves t
  | LConcat _ ts => targets_leaves ts end
with targets_leaves (ts : LValueSeq) : nat :=
  match ts with LNil => 0 | LCons t ts => target_leaves t + targets_leaves ts end.
Lemma target_leaves_nonnegative :
  (forall t, 0 <= target_leaves t) /\ (forall ts, 0 <= targets_leaves ts).
Proof. apply LValue_all_ind; intros; cbn; lia. Qed.

Fixpoint stmt_size (s : Stmt) : nat :=
  match s with
  | SNull _ | SDeclare _ _ _ | SAssign _ | SIncDec _ _ _ _ _ | SReturn _ _ => 1
  | SBlock _ _ _ ss => S (stmts_size ss)
  | SIf _ _ _ t f => S (stmt_size t + match f with None => 0 | Some x => stmt_size x end)
  | SCase _ _ _ _ arms => S (arms_size arms)
  | SFor _ _ i _ step b => S (stmts_size i + stmts_size step + stmt_size b)
  | SForeach _ _ _ _ b | SRepeat _ _ b => S (stmt_size b)
  end
with stmts_size (ss : StmtSeq) : nat :=
  match ss with SNil => 0 | SCons s ss => stmt_size s + stmts_size ss end
with arms_size (arms : CaseArmSeq) : nat :=
  match arms with CANil => 0 | CACons _ _ s arms | CADefault _ s arms => stmt_size s + arms_size arms end.
Lemma stmt_sizes_positive :
  (forall s, 0 < stmt_size s) /\ (forall ss, 0 <= stmts_size ss) /\
  (forall arms, 0 <= arms_size arms).
Proof. apply Stmt_all_ind; intros; cbn; lia. Qed.

Fixpoint output_holes (c : OutputContext) : nat :=
  match c with ChildResult _ => 1 | OutputConvert _ c => output_holes c end.
Lemma output_hole_unique : forall c, output_holes c = 1.
Proof. induction c; cbn; auto. Qed.
Print Assumptions expr_sizes_positive.
Print Assumptions target_leaves_nonnegative.
Print Assumptions stmt_sizes_positive.
Print Assumptions output_hole_unique.

Fixpoint captured_holes (c : CapturedInput) : nat :=
  match c with CapturedOld _ => 1 | CapturedConvert _ c => captured_holes c end.
Fixpoint compound_holes (c : CompoundContext) : nat :=
  match c with CompoundBinary _ _ l _ => captured_holes l
  | CompoundConvert _ c => compound_holes c end.
Fixpoint compound_binaries (c : CompoundContext) : nat :=
  match c with CompoundBinary _ _ _ _ => 1
  | CompoundConvert _ c => compound_binaries c end.
Lemma captured_hole_unique : forall c, captured_holes c = 1.
Proof. induction c; cbn; auto. Qed.
Lemma compound_hole_unique : forall c, compound_holes c = 1.
Proof. induction c; cbn; auto using captured_hole_unique. Qed.
Lemma compound_binary_unique : forall c, compound_binaries c = 1.
Proof. induction c; cbn; auto. Qed.
Print Assumptions compound_hole_unique.
Print Assumptions compound_binary_unique.

Definition converted_compound := CompoundConvert conversion89
 (CompoundBinary (ea 200 t9) BAdd (CapturedConvert conversion89 (CapturedOld t8)) widened_read).
Example converted_compound_one_old : compound_holes converted_compound = 1%nat.
Proof. apply compound_hole_unique. Qed.
Fail Definition nested_compound_binary : CompoundContext :=
 CompoundBinary (ea 0 t8) BAdd (CapturedOld t8) converted_compound.
Fail Definition missing_compound_old : CompoundContext := ClosedOperand widened_read.
