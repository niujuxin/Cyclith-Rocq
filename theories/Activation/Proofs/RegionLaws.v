From Stdlib Require Import Lia Bool List.
Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits
  Cyclith.Activation.Exec.Value
  Cyclith.Activation.Exec.HMap
  Cyclith.Activation.Exec.Operands
  Cyclith.Activation.Exec.Operators
  Cyclith.Activation.Exec.Region
  Cyclith.Activation.Exec.Prepare
  Cyclith.Activation.Exec.Invoke.
Require Import Cyclith.Activation.Spec.Storage
  Cyclith.Activation.Spec.Operators
  Cyclith.Activation.Spec.Address
  Cyclith.Activation.Spec.Deposit.
Require Import Cyclith.Activation.Proofs.BitLaws
  Cyclith.Activation.Proofs.StorageLaws
  Cyclith.Activation.Proofs.Operands.
Import ListNotations.
Local Open Scope Z_scope.

Definition Refines {A} (a b : Result A) := a <> Exhausted -> a = b.
Lemma refines_refl {A} (a : Result A) : Refines a a.
Proof. now intros _. Qed.
Lemma refines_next {A B} a b (k h : A -> Result B) :
  Refines a b -> (forall x, Refines (k x) (h x)) -> Refines (next a k) (next b h).
Proof.
  unfold Refines. intros H K N. destruct a; try contradiction; rewrite <- H by discriminate;
    try reflexivity. now apply K.
Qed.
Lemma refines_invoke d (r t : Runner) fn vs :
  (forall f e, Refines (r f e) (t f e)) -> Refines (invoke d r fn vs) (invoke d t fn vs).
Proof.
  intro H. unfold invoke. apply refines_next; [apply refines_refl|]. intro f.
  destruct (function_lifetime f); [apply refines_refl|]. destruct (Nat.eqb _ _);
    [apply refines_next; [apply H|intro]|]; apply refines_refl.
Qed.

(* Aliases and unpacked dimensions are the only cases whose result layout
   is not already in the row. No completeness of the WF checker is needed. *)
Lemma unique_layout d h k i l t : UniqueKeys (type_table d) ->
  HasLayout d h i l -> HasLayout d k i t -> l = t.
Proof.
  intros U. revert k i l t. induction h as [|h IH]; intros [|k] i l t; try contradiction.
  intros [e [E L]] [f [F T]]. apply (lookup_spec type_id_eq_dec _ _ _ U) in E.
  apply (lookup_spec type_id_eq_dec _ _ _ U) in F. rewrite E in F. injection F as <-.
  destruct (type_desc e) as [a|r j p|r j|def fs p|def j p ms|def j].
  1,2,4,5: repeat match goal with
    | H : exists _, _ |- _ => destruct H as [? H]
    | H : _ /\ _ |- _ => destruct H as [? H]
    end; congruence.
  - destruct L as [a [A ->]], T as [b [B ->]]. f_equal. eapply IH; eauto.
  - destruct L as [_ A], T as [_ B]. eapply IH; eauto.
Qed.

Theorem bounds_exact : forall r w i j,
  bounds r w = Done (i,j) <-> Bounds r w i j.
Proof.
  unfold bounds, Bounds. intros r w i j. destruct (endpoints r w) as [a b].
  rewrite next_done. split.
  - intros [u [U H]]. apply next_done in H. destruct H as [v [V E]].
    destruct (N.leb_spec u v); [|discriminate]. injection E as <- <-.
    rewrite safe_done, (position_spec _ _ _) in U. rewrite safe_done, (position_spec _ _ _) in V. intuition lia.
  - intros [[I J] [A B]]. exists i. rewrite safe_done, (position_spec _ _ _), next_done.
    split; [split; auto; lia|]. exists j. rewrite safe_done, (position_spec _ _ _).
    rewrite (proj2 (N.leb_le _ _) I). auto.
Qed.

Theorem region_exact : forall d t l w u,
  locate d t l w = Done u <-> Located d t l w u.
Proof.
  intros d t [p|r el] w u; cbn [locate Located]; rewrite next_done.
  - split.
    + intros [[r s] [D E]]. apply require_done in D. apply next_done in E.
      destruct E as [[i j] [B V]]. apply bounds_exact in B. rewrite done_eq in V.
      exists r,s,i,j. auto.
    + intros [r [s [i [j [D [B ->]]]]]]. exists (r,s). rewrite require_done,next_done.
      split; [exact D|]. exists (i,j). split; [now apply bounds_exact|reflexivity].
  - split.
    + intros [[i j] [B V]]. exists i,j. split; [now apply bounds_exact|now apply done_eq].
    + intros [i [j [B ->]]]. exists (i,j). split; [now apply bounds_exact|reflexivity].
Qed.

Lemma field_exact d fi u : locateField d fi = Done u <-> FieldRegion d fi u.
Proof.
  unfold locateField,FieldRegion. rewrite next_done. split.
  - intros [f [F E]]. apply next_done in E. destruct E as [p [P V]].
    apply require_done in F,P. rewrite done_eq in V. eauto.
  - intros [f [p [F [P ->]]]]. exists f. rewrite require_done,next_done.
    split; [exact F|]. exists p. rewrite require_done. auto.
Qed.

Lemma destination_exact d owner i k : destination d owner i = Done k <-> Destination d owner i k.
Proof.
  unfold destination,Destination. rewrite next_done. apply ex_iff_morphism. intro s.
  rewrite require_done. apply same_left. destruct (static_value s); [split; [discriminate|intuition discriminate]|].
  split.
  - destruct (writableb (value_role s)) eqn:W; [|discriminate]. rewrite require_done. intuition auto using writableb_sound.
  - intros [_ [W S]]. inversion W; now apply require_done.
Qed.

Theorem trace_exact : forall a path lo n s,
  traceSegment a path lo n = Some s <-> Traces a path lo n s.
Proof.
  induction a as [l k|l b IH u|l aa]; intros path lo n s;
    cbn [traceSegment Traces].
  - split; congruence.
  - destruct u as [i size|i|i count]; [apply IH|apply IH|].
    destruct path as [|j rest].
    + split; [discriminate|intros [? [? [E _]]]; discriminate].
    + split.
      * destruct (Nat.ltb_spec j count); [|discriminate]. intro E. exists j,rest.
        rewrite <- IH. auto.
      * intros [h [t [[= <- <-] [H T]]]]. rewrite (proj2 (Nat.ltb_lt _ _) H). now apply IH.
  - split; [discriminate|contradiction].
Qed.

Lemma same_leaf a b : sameLeaf a b = true <-> a = b.
Proof.
  destruct a as [[i|i] p], b as [[j|j] q]; unfold sameLeaf; cbn [sameSlot slot positions];
    try destruct (symbol_id_eq_dec i j); destruct (list_eq_dec Nat.eq_dec p q);
    cbn [andb]; split; intro H; try discriminate; try congruence; inversion H; subst; congruence.
Qed.

Lemma apart_exact s t : apartb s t = true <-> Apart s t.
Proof.
  unfold apartb,Apart,Covers,bitLimit. rewrite !orb_true_iff, !Z.leb_le, negb_true_iff,
    <- Bool.not_true_iff_false,same_leaf. split.
  - intros [[H|H]|H] a i [A I] [B J]; [congruence|lia|lia].
  - intro H. destruct (sameLeaf (leaf s) (leaf t)) eqn:E.
    + apply same_leaf in E. specialize (H (leaf t) (Z.max (startBit s) (startBit t))).
      rewrite E in H. destruct (Z_le_gt_dec (startBit s + Z.pos (spanWidth s)) (startBit t)); [tauto|].
      right. apply Z.nlt_ge. intro L. apply H; split; try reflexivity; lia.
    + left. left. intro D. apply (proj2 (same_leaf _ _)) in D. congruence.
Qed.

Theorem separate_exact : forall ss, separateb ss = true <-> Separate ss.
Proof.
  induction ss as [|h t IH]; cbn [separateb Separate]; [tauto|].
  rewrite andb_true_iff, IH,forallb_forall,Forall_forall. split; intros [H T];
    split; [intros x X; apply apart_exact; auto|exact T|intros x X; apply apart_exact; auto|exact T].
Qed.

Lemma single_exact a ss : singleSegment a = Done ss <-> exists p s,
  addressLayout a = Packed p /\ Traces a [] 0%Z (packed_width p) s /\ ss = [s].
Proof.
  unfold singleSegment. destruct (addressLayout a) as [p|r el].
  - rewrite next_done. split.
    + intros [s [E [= <-]]]. exists p,s. rewrite <- (trace_exact _ _ _ _ _), <- require_done. auto.
    + intros [q [s [[= <-] [T ->]]]]. exists s. rewrite require_done, (trace_exact _ _ _ _ _). auto.
  - split; [discriminate|intros [? [? [E _]]]; discriminate].
Qed.

Scheme Address_mut := Induction for Address Sort Prop
with Addresses_mut := Induction for Addresses Sort Prop.

Lemma segments_exact a ss : segments a = Done ss <-> Segments a ss.
Proof.
  revert ss. induction a as [l k|l b IH u|l aa IH| |a A tail T] using Address_mut with
    (P0 := fun aa => forall ss, segmentsAll aa = Done ss <-> SegmentsAll aa ss);
    intro ss; cbn [segments segmentsAll Segments SegmentsAll].
  1,2: apply single_exact.
  - apply IH.
  - apply done_eq.
  - rewrite next_done. apply ex_iff_morphism. intro hs. rewrite A,next_done. apply same_left.
    apply ex_iff_morphism. intro ts. now rewrite T,done_eq.
Qed.

Theorem split_exact : forall x ss top ws,
  splitPacked x ss top = Done ws <-> SplitAt x ss top ws.
Proof.
  intros x ss. induction ss as [|h tail IH]; intros top ws; cbn [SplitAt splitPacked].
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

Theorem placement_exact : forall a v ws,
  prepare a v = Done ws <-> Placement a v ws.
Proof.
  unfold prepare, Placement. intros a v ws. rewrite <- conforms_exact.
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

Theorem insert_lanes : forall x lo y i,
  0 <= lo -> lo + Z.pos (szWidth y) <= Z.pos (szWidth x) -> 0 <= i < Z.pos (szWidth x) ->
  lane (szValue (insertBits x lo y)) i =
    if (lo <=? i) && (i <? lo + Z.pos (szWidth y))
    then lane (szValue y) (i-lo) else lane (szValue x) i.
Proof.
  intros x lo y i L U I. unfold insertBits. cbn [szValue].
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
