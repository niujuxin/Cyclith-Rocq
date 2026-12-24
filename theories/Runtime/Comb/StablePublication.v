From Stdlib Require Import List.
Require Import Cyclith.Runtime.Comb.ConcreteComb Cyclith.Runtime.Comb.FlatEval.
Require Import Cyclith.Runtime.Comb.ExternalComb.
From Cyclith.Runtime Require Import Comb.DriverSemantics Comb.FlatOrder.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Exec.Operands.
From Cyclith.Activation.Exec Require Import Value Deposit Eval Address Output.
From Cyclith.Activation.Proofs Require Import Operands.
Require Import Cyclith.Check.Core.Layout.
Require Import Cyclith.Check.Core.Tables.
Require Import Cyclith.Check.Core.Aggregate.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Diagnostic Cyclith.Check.Access.
Import ListNotations.

(** Snapshot extension is checked at every hierarchy path. *)
Definition PublicationSnapshotLe (a b : HMap) := forall path,
  match descend path a, descend path b with
  | Some x, Some y => EnvLe (enter x) (enter y)
  | None, None => True
  | _, _ => False
  end.

Lemma publication_descend_app p q a :
  descend (p ++ q) a =
    match descend p a with Some x => descend q x | None => None end.
Proof.
  revert a. induction p as [|i p IH]; intro a; cbn; auto.
  destruct (child a i); cbn; auto.
Qed.

Lemma publication_collect_not_missing {A B} (f : A -> Result B) xs :
  (forall x, In x xs -> f x <> Missing) -> collect f xs <> Missing.
Proof.
  intro F. induction xs as [|x xs IH]; cbn [collect]; [discriminate|].
  destruct (f x) eqn:X; cbn [next]; try discriminate.
  - destruct (collect f xs) eqn:T; cbn [next]; try discriminate.
    exfalso. apply IH; [intros; apply F; now right|reflexivity].
  - exfalso. apply (F x (or_introl eq_refl)). exact X.
Qed.

Lemma publication_piece_not_missing path l k p : pieceWrite path l k p <> Missing.
Proof.
  unfold pieceWrite. destruct (addressPath _ _ _); cbn [require next]; [|discriminate].
  destruct (layoutAt _ _); cbn [require next]; [|discriminate].
  destruct l0; discriminate.
Qed.

Lemma publication_extract_not_missing d path env span : extractSpan d path env span <> Missing.
Proof.
  unfold extractSpan.
  destruct (table_lookup _ _ _); cbn [require next]; [|discriminate].
  destruct (shapeOf _ _); cbn [require next]; [|discriminate].
  destruct (lookup _ _); [|discriminate].
  destruct (_ && _)%bool; [discriminate|].
  apply publication_collect_not_missing. intros; apply publication_piece_not_missing.
Qed.

Lemma publication_extract_in d path e f span xs ys : EnvLe e f ->
  extractSpan d path e span = Done xs -> extractSpan d path f span = Done ys ->
  forall w, In w xs -> In w ys.
Proof.
  intros E. unfold extractSpan.
  destruct (table_lookup _ _ _); cbn [require next]; [|discriminate].
  destruct (shapeOf _ _); cbn [require next]; [|discriminate].
  destruct (lookup e (InstanceSlot (storage span))) as [v|] eqn:V.
  - rewrite (E _ _ V). intros X Y. assert (xs=ys) by congruence. now subst ys.
  - intros [= <-] Y w I. contradiction.
Qed.

Lemma publication_extracts_in d path e f spans xs ys : EnvLe e f ->
  collect (extractSpan d path e) spans = Done xs ->
  collect (extractSpan d path f) spans = Done ys ->
  forall w, In w (concat xs) -> In w (concat ys).
Proof.
  intro E. revert xs ys. induction spans as [|s spans IH]; intros xs ys X Y.
  - cbn [collect] in X,Y. injection X as <-. injection Y as <-. auto.
  - cbn [collect] in X,Y.
    apply next_done in X as [a [A X]]. apply next_done in X as [aa [AA X]].
    apply next_done in Y as [b [B Y]]. apply next_done in Y as [bb [BB Y]].
    injection X as <-. injection Y as <-. cbn [concat].
    intros w I. apply in_app_iff in I. apply in_app_iff. destruct I as [I|I].
    + left. exact (publication_extract_in _ _ _ _ _ _ _ E A B w I).
    + right. exact (IH _ _ AA BB w I).
Qed.

Lemma publication_process d path h p x y xs result : EnvLe (enter x) (enter y) ->
  processEffect d path h p x = Done xs -> Completed result ->
  processEffect d path h p y = result ->
  exists ys, result = Done ys /\ forall w, In w xs -> In w ys.
Proof.
  intros E A C B. unfold processEffect in A,B.
  apply next_done in A as [[out ws] [Run A]].
  destruct out as [v|env]; [discriminate|]. destruct ws; [|discriminate].
  destruct (activate_fellThrough_le _ _ _ _ _ _ _ E Run) as [other [Run' F]].
  rewrite Run' in B. cbn [next] in B.
  assert (N : next (collect (extractSpan d path other)
    (normalizedSpans d (bodyWrites d false p))) (fun patches => Done (concat patches)) <> Missing).
  { destruct (collect (extractSpan d path other) _) eqn:T; cbn [next]; try discriminate.
    exfalso. eapply publication_collect_not_missing; [|exact T].
    intros; apply publication_extract_not_missing. }
  destruct C as [->|[ys ->]]; [contradiction|]. exists ys. split; [reflexivity|].
  apply next_done in A as [aa [AA A]]. injection A as <-.
  apply next_done in B as [bb [BB B]]. injection B as <-.
  eapply publication_extracts_in; eassumption.
Qed.

Lemma publication_snapshot_extends boxes a b : Extends boxes a b -> PublicationSnapshotLe a b.
Proof. intro E. exact (extends_env boxes a b E). Qed.

Lemma publication_descend a b p x : PublicationSnapshotLe a b ->
  descend p a = Some x -> exists y, descend p b = Some y /\ EnvLe (enter x) (enter y).
Proof.
  intros E X. specialize (E p). rewrite X in E.
  destruct (descend p b) as [y|]; [now exists y|contradiction].
Qed.

Lemma publication_store_then {A} e f a v (out : A) : EnvLe e f ->
  SuccessLe (next (store e a v) (fun _ => Done out))
    (next (store f a v) (fun _ => Done out)).
Proof.
  intros E u D. apply next_done in D as [after [S D]].
  destruct (store_le _ _ _ _ _ E S) as [other [T _]]. now rewrite T.
Qed.

Lemma publication_continuous d owner h e f c : EnvLe e f ->
  SuccessLe (captureContinuous d owner h e c) (captureContinuous d owner h f c).
Proof.
  intro E. unfold captureContinuous.
  apply success_next; [now apply resolveTarget_le|intro a].
  apply success_next; [now apply runExpr_le|intro v].
  now apply publication_store_then.
Qed.

Lemma publication_external_input d parent child h x y e supplied row :
  EnvLe (enter x) (enter y) ->
  SuccessLe (externalInput d parent child h x e supplied row)
    (externalInput d parent child h y e supplied row).
Proof.
  intro E. unfold externalInput.
  apply success_next; [apply success_refl|intro q].
  apply success_next; [apply success_refl|intro binding].
  apply success_next; [|intro; apply success_refl].
  destruct binding; try apply success_refl. now apply runExpr_le.
Qed.

Lemma publication_external_output d parent h path x y e supplied outputs row :
  EnvLe (enter x) (enter y) ->
  SuccessLe (externalOutput d parent h path x e supplied outputs row)
    (externalOutput d parent h path y e supplied outputs row).
Proof.
  intro E. unfold externalOutput.
  apply success_next; [apply success_refl|intro q].
  apply success_next; [apply success_refl|intro raw].
  apply success_next; [apply success_refl|intro value].
  apply success_next; [apply success_refl|intro binding].
  apply success_next; [now apply captureOutput_le|intros [[addr val]|]];
    [now apply publication_store_then|apply success_refl].
Qed.

Lemma publication_independent {A} (xs ys : list (Result A)) :
  Forall2 SuccessLe xs ys -> SuccessLe (finishIndependent xs) (finishIndependent ys).
Proof.
  intros E out D. apply finishIndependent_done in D. subst xs.
  assert (ys = map Done out).
  { revert ys E. induction out as [|v vs IH]; intros ys E;
      inversion E as [|r s rs ss Head Tail]; subst; cbn; auto.
    f_equal; [exact (Head v eq_refl)|now apply IH]. }
  subst ys. apply finishIndependent_done. reflexivity.
Qed.

Lemma publication_external_call d clocks boxes h parent j path a b x y :
  EnvLe (enter x) (enter y) ->
  descend path a = Some x -> descend path b = Some y ->
  child x j = child y j ->
  SuccessLe (externalCall d clocks boxes h parent j path a)
    (externalCall d clocks boxes h parent j path b).
Proof.
  intros E X Y O. unfold externalCall.
  apply success_next; [apply success_refl|intro box].
  destruct (externalInterface d clocks j box); [|apply success_refl].
  rewrite X,Y. cbn [require next]. rewrite O.
  do 2 (apply success_next; [apply success_refl|intro]).
  apply success_next.
  - apply publication_independent. induction (dataInputs d clocks j); cbn; constructor; auto.
    now apply publication_external_input.
  - intro inputs. apply success_next; [|intro; apply success_refl].
    apply publication_independent. induction (dataOutputs d j); cbn; constructor; auto.
    now apply publication_external_output.
Qed.

Lemma publication_nodes a b p x y : PublicationSnapshotLe a b ->
  descend p a = Some x -> descend p b = Some y -> EnvLe (enter x) (enter y).
Proof. intros H X Y. specialize (H p). now rewrite X,Y in H. Qed.
