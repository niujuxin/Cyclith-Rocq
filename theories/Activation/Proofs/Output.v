From Stdlib Require Import Bool.
Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap Cyclith.Activation.Exec.Conversion Cyclith.Activation.Exec.Operands Cyclith.Activation.Exec.Eval Cyclith.Activation.Exec.Address Cyclith.Activation.Exec.Deposit Cyclith.Activation.Exec.Assignment Cyclith.Activation.Exec.Output.
Require Import Cyclith.Activation.Spec.Storage Cyclith.Activation.Spec.Bits Cyclith.Activation.Spec.Eval Cyclith.Activation.Spec.Address Cyclith.Activation.Spec.Deposit Cyclith.Activation.Spec.Output Cyclith.Activation.Spec.Claims.
Require Import Cyclith.Activation.Proofs.Operands Cyclith.Activation.Proofs.Eval Cyclith.Activation.Proofs.Address Cyclith.Activation.Proofs.Deposit.

Lemma cast_layout d cv x v : Cast d cv x v -> exists l,
  shapeOf d (conversion_to cv) = Some l /\ ValueFits l v.
Proof.
  intros [p [q [y [_ [Q [[_ [_ [W _]]] ->]]]]]].
  unfold packedAtb in Q. fold (shapeOf d (conversion_to cv)) in Q.
  destruct (shapeOf _ _) as [[t|]|]; try discriminate. injection Q as ->.
  exists (Packed q). auto.
Qed.
Lemma cast_result d cv r v : castResult d cv r = Done v <->
  exists x, r = Done (VBits x) /\ Cast d cv x v.
Proof.
  unfold castResult,atType. rewrite next_done. split.
  - intros [l [_ H]]. apply boundary in H. destruct H as [_ H].
    apply packed_next in H. destruct H as [x [X C]]. exists x. now rewrite cast_exact in C.
  - intros [x [X C]]. destruct (cast_layout _ _ _ _ C) as [l [L F]].
    exists l. rewrite require_done,boundary. split; [exact L|]. split; [exact F|].
    apply packed_next. exists x. now rewrite cast_exact.
Qed.
Theorem output_exact : OutputExact.
Proof.
  unfold OutputExact. intros d childValue ctx. induction ctx as [i|cv inner IH]; intro v;
    cbn [runOutput OutputEval].
  - unfold atType. rewrite next_done. apply ex_iff_morphism. intro l.
    rewrite require_done,boundary,done_eq. split; intros [L [F ->]]; auto.
  - rewrite cast_result. apply ex_iff_morphism. intro x. now rewrite IH.
Qed.
Lemma output_shape d childValue ctx v : runOutput d childValue ctx = Done v ->
  exists l, shapeOf d (outputType ctx) = Some l /\ ValueFits l v.
Proof.
  rewrite (output_exact _ _ _ _). destruct ctx; cbn [OutputEval outputType].
  - intros [l [L [F ->]]]. eauto.
  - intros [x [_ C]]. now apply cast_layout in C.
Qed.

Theorem output_progress : OutputProgress.
Proof.
  unfold OutputProgress. intros d i ctx l childValue. induction ctx as [j|cv inner IH];
    cbn [outputb runOutput]; intros B L F.
  - unfold sameLayoutb in B. rewrite L in B. destruct (shapeOf d j) as [t|] eqn:T; [|discriminate].
    destruct (layout_dec l t); [subst t|discriminate]. exists childValue.
    unfold atType. rewrite T. cbn [require next]. now apply checked_done.
  - rewrite !andb_true_iff in B. destruct B as [I [O [E [P Q]]]].
    unfold equalb in E. destruct (type_id_eq_dec _ _) as [T|]; [|discriminate].
    destruct (IH I L F) as [v V]. destruct (output_shape _ _ _ _ V) as [t [S A]].
    unfold packedTypeb in P,Q. destruct (packedAtb d (conversion_to cv)) as [q|] eqn:D; [|discriminate].
    rewrite T in P. unfold packedAtb in P. unfold shapeOf in S. rewrite S in P.
    destruct t as [p|]; [|discriminate]. destruct v as [x|]; [|contradiction].
    cbn [ValueFits] in A. assert (R : packedAtb d (conversion_from cv) = Some p).
    { rewrite T. unfold packedAtb. now rewrite S. }
    assert (C : exists y, runConversion d cv x = Some y).
    { unfold runConversion,convertPacked. rewrite R,D,(proj2 (Pos.eqb_eq _ _) A).
      unfold ordinary in O. destruct (conversion_kind cv); try discriminate; eauto. }
    destruct C as [y Y]. exists (VBits y). apply cast_result. exists x. split; [exact V|].
    apply cast_exact. now rewrite Y.
Qed.

Theorem transfer_exact : TransferExact.
Proof.
  unfold TransferExact. intros d parent R run env binding childValue write H.
  destruct binding as [| |target ctx|reason|]; cbn [captureOutput OutputTransfer];
    try solve [split; [discriminate|contradiction]].
  - rewrite next_done. split.
    + intros [a [A B]]. apply next_done in B. destruct B as [v [V [= <-]]].
      exists a,v. rewrite <- (target_exact _ _ _ _ _ _ _ H), <- (output_exact _ _ _ _). auto.
    + intros [a [v [A [V ->]]]]. exists a. rewrite (target_exact _ _ _ _ _ _ _ H),next_done.
      split; [exact A|]. exists v. now rewrite (output_exact _ _ _ _).
  - apply done_eq.
Qed.
Theorem output_layout : OutputLayout.
Proof.
  unfold OutputLayout. intros d parent run env port binding childValue a v U B E.
  destruct binding as [| |target ctx| |]; try discriminate.
  unfold BindingOK in B. destruct (port_direction port); [contradiction|].
  destruct B as [_ [_ [[h [k [l [L M]]]] _]]]. cbn [captureOutput] in E.
  apply next_done in E. destruct E as [addr [A E]]. apply next_done in E.
  destruct E as [y [Y [= -> ->]]]. apply resolved_shape in A. apply layoutOf_sound in A.
  destruct (output_shape _ _ _ _ Y) as [t [T F]]. apply layoutOf_sound in T.
  unfold targetType in A. rewrite <- (unique_layout _ _ _ _ _ _ U L A), (unique_layout _ _ _ _ _ _ U M T).
  exact F.
Qed.
Theorem transfer_effect : TransferEffect.
Proof.
  unfold TransferEffect. intros d parent R run env binding childValue write after H C S.
  split; [now apply (transfer_exact d parent R run env binding childValue write H)|].
  destruct write as [[a v]|]; cbn [storeOutput OutputEffect] in *.
  - exact (store_effect _ _ _ _ S).
  - now injection S.
Qed.
