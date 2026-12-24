From Stdlib Require Import Lia.
Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.Operands Cyclith.Activation.Exec.Operators.
Require Import Cyclith.Activation.Spec.Rules Cyclith.Activation.Spec.Bits Cyclith.Activation.Spec.Operators Cyclith.Activation.Spec.Claims.
Require Import Cyclith.Activation.Proofs.BitLaws Cyclith.Activation.Proofs.StorageLaws Cyclith.Activation.Proofs.Operands.
Import ListNotations.
Local Open Scope Z_scope.

Theorem division_pair : DivisionPair.
Proof.
  unfold DivisionPair. intros p x y q r [D [-> ->]]. cbn [binary].
  apply Z.eqb_neq in D. now rewrite D.
Qed.

Lemma raw_nonnegative x : 0 <= raw x.
Proof.
  unfold raw. rewrite <- (toLSB_unsigned _ (szValue x) ltac:(lia)). apply digits_range.
Qed.
Theorem shift_lanes : ShiftLanes.
Proof.
  unfold ShiftLanes. intros left arith x y i I. pose proof (raw_nonnegative y) as Y.
  unfold shift, atInput, number. cbn [szValue]. rewrite lane_of_Z by lia.
  destruct left; cbn [negb andb].
  - rewrite Z.shiftl_spec by lia. destruct (Z.leb_spec 0 (i - raw y)).
    + rewrite Z.min_l by lia. destruct (Z.ltb_spec (i - raw y) (Z.pos (szWidth x))); [|lia]. reflexivity.
    + rewrite Z.testbit_neg_r by lia. reflexivity.
  - rewrite Z.shiftr_spec by lia. destruct (Z.leb_spec 0 (i + raw y)); [|lia].
    cbn [andb]. destruct (Z.ltb_spec (i + raw y) (Z.pos (szWidth x))).
    + rewrite Z.min_l by lia. destruct arith; [|reflexivity].
      unfold lane. rewrite <- (bits.mod_signed (szValue x)). symmetry. apply Z.mod_pow2_bits_low. lia.
    + destruct arith.
      * unfold lane. now rewrite bits.testbit_signed_high, bits.testbit_sign by lia.
      * unfold raw in *. apply bits.testbit_high; lia.
Qed.

Theorem bounds_exact : BoundsExact.
Proof.
  unfold BoundsExact, bounds, Bounds. intros r w i j. destruct (endpoints r w) as [a b].
  rewrite next_done. split.
  - intros [u [U H]]. apply next_done in H. destruct H as [v [V E]].
    destruct (N.leb_spec u v); [|discriminate]. injection E as <- <-.
    rewrite safe_done, (position_spec _ _ _) in U. rewrite safe_done, (position_spec _ _ _) in V. intuition lia.
  - intros [[I J] [A B]]. exists i. rewrite safe_done, (position_spec _ _ _), next_done.
    split; [split; auto; lia|]. exists j. rewrite safe_done, (position_spec _ _ _).
    rewrite (proj2 (N.leb_le _ _) I). auto.
Qed.
Lemma extract_exact x start w v : extract x start w = Done v <-> Slice x start w v.
Proof.
  unfold extract, Slice. rewrite next_done. apply ex_iff_morphism. intro y.
  rewrite safe_done, (slice_exact _ _ _ _ _), done_eq. tauto.
Qed.
Theorem member_exact : MemberExact.
Proof.
  unfold MemberExact, memberValue, Member. intros d f x v. rewrite next_done.
  split.
  - intros [s [S H]]. apply next_done in H. destruct H as [p [P E]].
    apply require_done in S,P. apply extract_exact in E. eauto.
  - intros [s [p [S [P E]]]]. exists s. rewrite require_done, next_done.
    split; [exact S|]. exists p. now rewrite require_done, extract_exact.
Qed.
Theorem selection_exact : SelectionExact.
Proof.
  unfold SelectionExact. intros d t [x|xs] w v; cbn [selectValue SelectedValue].
  - rewrite next_done. split.
    + intros [[r s] [D H]]. apply next_done in H. destruct H as [[i j] [B E]].
      apply require_done in D. apply (bounds_exact _ _ _ _) in B. apply extract_exact in E.
      exists r,s,i,j. auto.
    + intros [r [s [i [j [D [B E]]]]]]. exists (r,s). rewrite require_done.
      split; [exact D|]. rewrite next_done. exists (i,j). split; [now apply bounds_exact|now apply extract_exact].
  - split.
    + destruct (shapeOf d t) as [[p|r el]|] eqn:D; try discriminate.
      rewrite next_done. intros [[i j] [B V]]. exists r,el,i,j. split; [reflexivity|].
      split; [now apply bounds_exact|]. destruct w; [now apply require_done|now apply done_eq|now apply done_eq].
    + intros [r [el [i [j [D [B E]]]]]]. rewrite D, next_done. exists (i,j).
      split; [now apply bounds_exact|]. destruct w; [now apply require_done|now apply done_eq|now apply done_eq].
Qed.
Theorem concat_order : ConcatOrder.
Proof.
  unfold ConcatOrder. induction xs as [|x xs IH]; intro z; [discriminate|].
  destruct xs as [|y ys].
  - intros [= <-]. cbn [rev flat_map app]. now rewrite app_nil_r.
  - change (concatenate (map VBits (x::y::ys))) with (option_map (joinBits x) (concatenate (map VBits (y::ys)))).
    destruct (concatenate (map VBits (y::ys))) as [a|] eqn:A; [|discriminate]. intros [= <-].
    change (toLSB (szValue (joinBits x a))) with (toLSB (catBits (szValue x) (szValue a))).
    rewrite (toLSB_cat _ _ (szValue x) (szValue a)), (IH a eq_refl).
    change (rev (x::y::ys)) with (rev (y::ys) ++ [x]). rewrite flat_map_app. cbn [flat_map app]. now rewrite app_nil_r.
Qed.

Theorem binary_domain : BinaryDomain.
Proof.
  unfold BinaryDomain. intros op p x y. destruct op; cbn [binary];
    try solve [split; [intros _ [E|E]; discriminate|intros; eexists; reflexivity]].
  all: destruct (Z.eqb_spec (integer p y) 0);
    [split; [intros [z H]; discriminate|intro H; exfalso; apply H; auto]|
     split; [auto|intros; eexists; reflexivity]].
Qed.
