From Stdlib Require Import Lia Bool List.
Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap Cyclith.Activation.Exec.Operands Cyclith.Activation.Exec.Address Cyclith.Activation.Exec.Deposit.
Require Import Cyclith.Activation.Spec.Storage Cyclith.Activation.Spec.Operators Cyclith.Activation.Spec.Address Cyclith.Activation.Spec.Deposit Cyclith.Activation.Spec.Claims.
Require Import Cyclith.Activation.Proofs.BitLaws Cyclith.Activation.Proofs.StorageLaws Cyclith.Activation.Proofs.Operands Cyclith.Activation.Proofs.Address.
Import ListNotations.
Local Open Scope Z_scope.

Theorem split_exact : SplitExact.
Proof.
  unfold SplitExact. intros x ss. induction ss as [|h tail IH]; intros top ws; cbn [SplitAt splitPacked].
  - destruct (Z.eqb_spec top 0); [rewrite done_eq; tauto|split; [discriminate|tauto]].
  - rewrite next_done. split.
    + intros [y [Y E]]. apply next_done in E. destruct E as [rest [R [= <-]]].
      rewrite require_done,(slice_exact _ _ _ _ _) in Y. apply IH in R.
      exists (top - Z.pos (spanWidth h)), (Build_SzBits (spanWidth h) y), rest.
      split; [lia|]. split; [exists y; auto|auto].
    + intros [lo [y [rest [-> [[z [[= ->] S]] [R ->]]]]]].
      replace (lo + Z.pos (spanWidth h) - Z.pos (spanWidth h)) with lo by lia.
      exists z. rewrite require_done,(slice_exact _ _ _ _ _),next_done. split; [exact S|].
      exists rest. rewrite IH. auto.
Qed.
Lemma array_exact a entry w : arrayPiece a entry = Done w <-> ArrayPiece a entry w.
Proof.
  unfold arrayPiece, ArrayPiece. rewrite next_done. split.
  - intros [s [S [= <-]]]. rewrite require_done,(trace_exact _ _ _ _ _) in S. auto.
  - destruct w as [s x]. cbn [region payload]. intros [S ->]. exists s.
    rewrite require_done,(trace_exact _ _ _ _ _). auto.
Qed.
Lemma arrays_exact a xs ws : collect (arrayPiece a) xs = Done ws <-> Forall2 (ArrayPiece a) xs ws.
Proof.
  rewrite collect_exact. split; intro H; induction H; constructor; auto; now apply array_exact.
Qed.
Theorem placement_exact : PlacementExact.
Proof.
  unfold PlacementExact, prepare, Placement. intros a v ws. rewrite <- conforms_exact.
  destruct (conforms _ _); [|split; [discriminate|intuition discriminate]].
  rewrite next_done. split.
  - intros [ys [P E]]. destruct (separateb (map region ys)) eqn:B; [|discriminate].
    injection E as <-. split; [reflexivity|]. split; [|now apply separate_exact].
    destruct v as [x|vs]; [|now apply arrays_exact]. apply next_done in P.
    destruct P as [ss [S X]]. exists ss. split; [now apply segments_exact|now apply split_exact].
  - intros [_ [P S]]. exists ws. rewrite (proj2 (separate_exact _) S). split; [|reflexivity].
    destruct v as [x|vs]; [|now apply arrays_exact]. rewrite next_done.
    destruct P as [ss [A B]]. exists ss. now rewrite segments_exact,(split_exact _ _ _ _).
Qed.

Theorem insert_lanes : InsertLanes.
Proof.
  unfold InsertLanes. intros x lo y i L U I. unfold insertBits. cbn [szValue].
  rewrite patch_spec, !lane_of_Z, !Z.shiftl_spec by lia.
  destruct (Z.leb_spec lo i).
  - destruct (Z.ltb_spec i (lo + Z.pos (szWidth y))).
    + rewrite Z.ones_spec_low by lia. reflexivity.
    + rewrite Z.ones_spec_high by lia. reflexivity.
  - rewrite (Z.testbit_neg_r (Z.ones _) (i-lo)) by lia. reflexivity.
Qed.

Lemma deposited e w e' : depositOne e w = Done e' <-> exists x,
  readLeaf e (leaf (region w)) = Some x /\ szWidth (payload w) = spanWidth (region w) /\
  0 <= startBit (region w) /\ bitLimit (region w) <= Z.pos (szWidth x) /\
  writeLeaf e (leaf (region w)) (insertBits x (startBit (region w)) (payload w)) = Some e'.
Proof.
  unfold depositOne. rewrite next_done. apply ex_iff_morphism. intro x. rewrite fetch_done.
  apply same_left. destruct (_ && _) eqn:G.
  - rewrite require_done. rewrite !andb_true_iff,Pos.eqb_eq,!Z.leb_le in G. tauto.
  - split; [discriminate|]. intros [A [B [C _]]].
    assert (T : (Pos.eqb (szWidth (payload w)) (spanWidth (region w)) &&
      (0 <=? startBit (region w)) && (bitLimit (region w) <=? Z.pos (szWidth x))) = true)
      by (rewrite !andb_true_iff,Pos.eqb_eq,!Z.leb_le; auto). congruence.
Qed.
Lemma one_domain e w : (exists e', depositOne e w = Done e') <-> Ready e w.
Proof.
  unfold Ready. split.
  - intros [e' E]. apply deposited in E. destruct E as [x [R [W [L [H _]]]]]. eauto 6.
  - intros [x [R [W [L H]]]].
    destruct (proj2 (writeLeaf_domain e (leaf (region w))
      (insertBits x (startBit (region w)) (payload w))) (ex_intro _ x (conj R eq_refl))) as [e' E].
    exists e'. apply deposited. exists x. auto.
Qed.
Lemma ready_after e h mid w : depositOne e h = Done mid -> (Ready mid w <-> Ready e w).
Proof.
  rewrite deposited. intros [x [X [_ [_ [_ W]]]]]. unfold Ready.
  destruct (sameLeaf (leaf (region h)) (leaf (region w))) eqn:E.
  - apply same_leaf in E. rewrite <- E, (writeLeaf_same _ _ _ _ W), X.
    split; intros [z [[= <-] H]]; eexists; split; [reflexivity|exact H|reflexivity|exact H].
  - rewrite (writeLeaf_other _ _ _ _ _ W); [reflexivity|].
    intro F. apply (proj2 (same_leaf _ _)) in F. congruence.
Qed.
Theorem deposit_domain : DepositDomain.
Proof.
  unfold DepositDomain. intros e ws. revert e. induction ws as [|h tail IH]; intro e; cbn [deposit].
  - split; [intro; constructor|eauto].
  - split.
    + intros [e' E]. apply next_done in E. destruct E as [mid [W T]]. constructor.
      * apply one_domain. eauto.
      * apply Forall_forall. intros w M. apply (proj1 (ready_after _ _ _ w W)).
        apply (proj1 (Forall_forall _ _) (proj1 (IH mid) (ex_intro _ e' T)) w M).
    + intro F. inversion F as [|? ? H T]; subst. apply one_domain in H. destruct H as [mid W].
      rewrite W. cbn [next]. apply IH. rewrite Forall_forall in T |- *. intros w M.
      apply (proj2 (ready_after _ _ _ w W)). auto.
Qed.

Lemma one_effect e h mid : depositOne e h = Done mid -> Effect e [h] mid.
Proof.
  rewrite deposited. intros [x [X [W [L [H D]]]]]. unfold bitLimit in H.
  pose proof (writeLeaf_same _ _ _ _ D) as Y. unfold Effect. split.
  - intros w a i [<-|[]] [<- I]. unfold bitLimit in I. unfold readLane. rewrite Y.
    change (i <? Z.pos (szWidth (insertBits x (startBit (region h)) (payload h))))
      with (i <? Z.pos (szWidth x)).
    rewrite (proj2 (Z.leb_le 0 i) ltac:(lia)),
      (proj2 (Z.ltb_lt i (Z.pos (szWidth x))) ltac:(lia)).
    cbn [andb]. rewrite (insert_lanes x _ (payload h) i L ltac:(lia) ltac:(lia)).
    rewrite <- W in I.
    now rewrite (proj2 (Z.leb_le _ _) (proj1 I)), (proj2 (Z.ltb_lt _ _) (proj2 I)).
  - intros a i F. specialize (F h (or_introl eq_refl)). unfold Covers, bitLimit in F.
    unfold readLane. destruct (sameLeaf (leaf (region h)) a) eqn:A.
    + apply same_leaf in A. subst a. rewrite Y,X.
      change (i <? Z.pos (szWidth (insertBits x (startBit (region h)) (payload h))))
        with (i <? Z.pos (szWidth x)).
      destruct (_ && _) eqn:G; [|reflexivity]. rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in G.
      rewrite (insert_lanes x _ (payload h) i L ltac:(lia) G).
      rewrite <- W in F.
      destruct (Z.leb_spec (startBit (region h)) i),
        (Z.ltb_spec i (startBit (region h) + Z.pos (szWidth (payload h))));
        try reflexivity. exfalso. apply F. auto.
    + rewrite (writeLeaf_other _ _ _ _ _ D); [reflexivity|].
      intro E. apply (proj2 (same_leaf _ _)) in E. congruence.
Qed.
Theorem deposit_effect : DepositEffect.
Proof.
  unfold DepositEffect. intros e ws. revert e. induction ws as [|h tail IH]; intros e e' S D.
  - cbn [deposit] in D. injection D as <-. split; [intros w a i []|intros; reflexivity].
  - cbn [deposit] in D. apply next_done in D. destruct D as [mid [A B]].
    cbn [map Separate] in S. destruct S as [Q S]. rewrite Forall_forall in Q.
    destruct (IH mid e' S B) as [On Off], (one_effect _ _ _ A) as [Hit Keep]. split.
    + intros w a i [<-|M] C.
      * rewrite (Off a i); [exact (Hit h a i (or_introl eq_refl) C)|].
        intros u M. exact (Q (region u) (in_map region tail u M) a i C).
      * exact (On w a i M C).
    + intros a i F. rewrite Off; [apply Keep; intros w [<-|[]]; apply F; now left|].
      intros w M. apply F. now right.
Qed.
Theorem deposit_fits : DepositFits.
Proof.
  unfold DepositFits. intros d owner e ws. revert e. induction ws as [|h tail IH]; intros e e' F D.
  - cbn [deposit] in D. injection D as <-. exact F.
  - cbn [deposit] in D. apply next_done in D. destruct D as [mid [A B]].
    apply deposited in A. destruct A as [x [_ [_ [_ [_ W]]]]].
    eapply IH; [|exact B]. eapply writeLeaf_fits; eauto.
Qed.
Theorem store_effect : StoreEffect.
Proof.
  unfold StoreEffect, Stored. intros e a v e'. destruct a as [l k|l b u|l aa]; cbn [store]; rewrite next_done.
  1: { intros [x [X [= <-]]]. apply checked_done in X. destruct X as [-> F].
    split; [exact F|]. split; [apply lookup_bind|intros j N; now apply lookup_other]. }
  all: intros [ws [P E]]; apply placement_exact in P; exists ws; split;
    [exact P|exact (deposit_effect _ _ _ (proj2 (proj2 P)) E)].
Qed.
