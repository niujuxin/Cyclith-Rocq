From Stdlib Require Import Lia.
Require Export Cyclith.Runtime.Trace.ExpressionView.
Require Import Cyclith.Activation.Exec.Value.
Require Import Cyclith.Activation.Exec.SzBits.
Require Import Cyclith.Activation.Spec.Storage.
Require Import Cyclith.Activation.Proofs.BitLaws.
Import ListNotations.

(* Shape remembers the boundaries between flattened subtrees, including
   empty arrays. Equal lane streams alone would lose these boundaries. *)
Lemma shape_lanes_length v u : valueShape v = valueShape u ->
  List.length (valueLanes v) = List.length (valueLanes u).
Proof.
  revert u. induction v as [x|xs IH] using Value_ind; intros [y|ys] H;
    cbn [valueShape] in H; try discriminate.
  - injection H as W. cbn [valueLanes]. rewrite !toLSB_length. now rewrite W.
  - cbn [valueLanes]. revert ys H. induction xs as [|x xs I];
      intros [|y ys] H; cbn in H; try discriminate; cbn; auto.
    injection H as X XS. rewrite !length_app. f_equal.
    + inversion IH; subst. auto.
    + apply I; [now inversion IH|now f_equal].
Qed.

Lemma lanes_app_inj {A} (xs ys us vs : list A) :
  List.length xs = List.length us -> xs ++ ys = us ++ vs ->
  xs = us /\ ys = vs.
Proof.
  revert us. induction xs as [|x xs IH]; intros [|u us] W E;
    cbn in W, E; try discriminate; [auto|].
  injection E as -> E. destruct (IH us ltac:(lia) E) as [-> ->]. auto.
Qed.

Theorem value_extensionality : forall v u,
  valueShape v = valueShape u -> valueLanes v = valueLanes u -> v = u.
Proof.
  intro v. induction v as [x|xs IH] using Value_ind; intros [y|ys] H L;
    cbn [valueShape] in H; try discriminate.
  - injection H as W. f_equal. apply sz_ext; [exact W|].
    cbn [valueLanes] in L.
    rewrite <- (toLSB_unsigned _ (szValue x) ltac:(lia)),
      <- (toLSB_unsigned _ (szValue y) ltac:(lia)). now rewrite L.
  - f_equal. revert ys H L. induction xs as [|x xs I]; intros [|y ys] H L;
      cbn in H; try discriminate; [reflexivity|].
    injection H as X XS. cbn [valueLanes flat_map] in L.
    assert (W : List.length (valueLanes x) = List.length (valueLanes y)).
    { apply shape_lanes_length. exact X. }
    destruct (lanes_app_inj _ _ _ _ W L) as [Head Tail].
    inversion IH; subst. f_equal; [auto|]. apply I; auto. now f_equal.
Qed.

Lemma valueLanes_length l v : ValueFits l v ->
  List.length (valueLanes v) = N.to_nat (sizeOf l).
Proof.
  revert v. induction l as [p|r el IH]; intros [x|xs] F;
    cbn [ValueFits] in F; try contradiction.
  - cbn [valueLanes sizeOf]. rewrite toLSB_length, F. reflexivity.
  - destruct F as [Len Fits]. cbn [valueLanes sizeOf].
    rewrite N2Nat.inj_mul, <- Len, Nat2N.id.
    clear Len. induction Fits; cbn; [reflexivity|].
    rewrite length_app, (IH _ H), IHFits. lia.
Qed.

Lemma shape_preserves_fits v u : valueShape v = valueShape u ->
  forall k, ValueFits k v <-> ValueFits k u.
Proof.
  revert u. induction v as [x|xs IH] using Value_ind; intros [y|ys] H k;
    cbn [valueShape] in H; try discriminate.
  - injection H as W. destruct k; cbn [ValueFits]; [now rewrite W|tauto].
  - injection H as S. destruct k as [p|r el]; cbn [ValueFits]; [tauto|].
    assert (Len : List.length xs = List.length ys).
    { apply (f_equal (@List.length ValueShape)) in S. now rewrite !length_map in S. }
    rewrite Len. apply and_iff_compat_l. clear Len.
    revert ys S. induction xs as [|x xs I]; intros [|y ys] S;
      cbn in S; try discriminate; [tauto|].
    injection S as X XS. rewrite !Forall_cons_iff.
    inversion IH; subst.
    match goal with K : forall u, _ |- _ => specialize (K y X el) end.
    assert (T : Forall (ValueFits el) xs <-> Forall (ValueFits el) ys).
    { apply I; auto. }
    tauto.
Qed.

Lemma fits_same_shape l v u : ValueFits l v -> ValueFits l u ->
  valueShape v = valueShape u /\ (forall k, ValueFits k v <-> ValueFits k u).
Proof.
  intros V U. assert (S : valueShape v = valueShape u).
  { revert v u V U. induction l as [p|r el IH]; intros [x|xs] [y|ys] V U;
      cbn [ValueFits] in V, U; try contradiction.
    - cbn [valueShape]. congruence.
    - destruct V as [LV FV], U as [LU FU].
      assert (Len : List.length xs = List.length ys) by lia.
      clear LV LU. cbn [valueShape]. f_equal. revert ys Len FU.
      induction FV; intros [|y ys] Len FU; cbn in Len; try discriminate;
        cbn; [reflexivity|].
      inversion FU; subst. f_equal; [eapply IH; eassumption|].
      apply IHFV; auto. }
  split; [exact S|now apply shape_preserves_fits].
Qed.
