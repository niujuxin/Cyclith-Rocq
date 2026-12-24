From Stdlib Require Import Lia.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Core.Layout Cyclith.Check.Core.Packed Cyclith.Check.Core.Expr.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Conversion.
Require Import Cyclith.Activation.Spec.Rules Cyclith.Activation.Spec.Bits Cyclith.Activation.Spec.Claims.
Require Import Cyclith.Activation.Proofs.BitLaws.
Local Open Scope Z_scope.

(* Characterize the Stdlib choice without referring to a division algorithm.
   The remainder interval for one dividend has length |b|, so two valid
   remainders cannot differ by a nonzero multiple of b. *)
Theorem divrem_exact : DivRemExact.
Proof.
  unfold DivRemExact. intros a b q r.
  unfold DivRem. split.
  - intros [B [-> ->]]. repeat split; auto using Z.quot_rem, Z.rem_bound_abs.
    destruct (Z.eq_dec (Z.rem a b) 0); auto using Z.rem_sign_nz.
  - intros [B [E [R S]]]. split; [exact B|].
    pose proof (Z.quot_rem a b B) as E'.
    pose proof (Z.rem_bound_abs a b B) as R'.
    assert (S' : Z.rem a b = 0 \/ Z.sgn (Z.rem a b) = Z.sgn a).
    { destruct (Z.eq_dec (Z.rem a b) 0); auto using Z.rem_sign_nz. }
    remember (Z.rem a b) as r'. remember (Z.quot a b) as q'.
    assert (D : - Z.abs b < r - r' < Z.abs b).
    { destruct a, r, r'; cbn [Z.sgn] in S,S'; lia. }
    assert (F : Z.abs (b * (q' - q)) < Z.abs b).
    { replace (b * (q' - q)) with (r - r') by lia. lia. }
    rewrite Z.abs_mul in F. assert (q' = q) by nia. subst q'. split; lia.
Qed.

Theorem resize_binding : ResizeBinding.
Proof.
  unfold ResizeBinding. intros w m x sign i.
  intros W I. unfold Resize. destruct (i <? w) eqn:E.
  - apply Z.ltb_lt in E. now apply resize_low.
  - apply Z.ltb_ge in E. apply resize_high; lia.
Qed.

Theorem write_binding : WriteBinding.
Proof.
  unfold WriteBinding. intros w x m a k b i I.
  rewrite !patch_spec by lia. reflexivity.
Qed.

Lemma convert_exact : ConvertExact.
Proof.
  unfold ConvertExact. intros k p q x y.
  unfold convertPacked, Converted.
  destruct (Pos.eqb_spec (szWidth x) (packed_width p)) as [W|W].
  2: split; [discriminate|tauto].
  destruct k.
  4: split; [discriminate|tauto].
  all: split.
  1,3,5: intros [= <-]; split; [discriminate|]; split; [exact W|];
      split; [reflexivity|]; intros i Hi; cbn [szValue ExtendSign];
      rewrite <- W; apply resize_binding; lia.
  all: destruct y as [n v]; intros [_ [_ [E H]]]; cbn in E; subst n;
      cbn [szValue ExtendSign] in H; f_equal; f_equal; apply lane_ext; [lia|];
      intros i Hi; rewrite resize_binding by lia; rewrite <- W in H; symmetry; exact (H i Hi).
Qed.

Theorem conversion_binding : ConversionBinding.
Proof.
  unfold ConversionBinding. intros d a cv e p q x y.
  intros [_ [_ [F [T _]]]] P Q. unfold runConversion.
  rewrite F,T,P,Q. apply convert_exact.
Qed.

Theorem conversion_progress : ConversionProgress.
Proof.
  unfold ConversionProgress. intros d a cv e p q x.
  intros [_ [K [F [T _]]]] P Q W. unfold runConversion, convertPacked.
  apply Pos.eqb_eq in W. rewrite F,T,P,Q,W.
  destruct (conversion_kind cv); try contradiction; eauto.
Qed.
