From Stdlib Require Import Lia.
Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap Cyclith.Activation.Exec.Operands Cyclith.Activation.Exec.Operators Cyclith.Activation.Exec.Eval Cyclith.Activation.Exec.Address.
Require Import Cyclith.Activation.Spec.Storage Cyclith.Activation.Spec.Operators Cyclith.Activation.Spec.Eval Cyclith.Activation.Spec.Address Cyclith.Activation.Spec.Claims.
Require Import Cyclith.Activation.Proofs.Operands Cyclith.Activation.Proofs.Operators Cyclith.Activation.Proofs.Eval.
Import ListNotations.

Theorem region_exact : RegionExact.
Proof.
  unfold RegionExact. intros d t [p|r el] w u; cbn [locate Located]; rewrite next_done.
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
Lemma window_exact d owner (R : Body) (run : Runner) env s w
  (H : forall f e out, run f e = Done out <-> R f e out) :
  runWindow d owner run env s = Done w <-> WindowEval d owner R env s w.
Proof.
  destruct s as [x|r|x n|x n]; cbn [runWindow WindowEval]; fold (Eval d owner R env) (runExpr d owner run env).
  2: apply done_eq.
  - rewrite (index_exact _ _ _ Single). apply ex_iff_morphism. intro z. apply ex_iff_morphism. intro p.
    now rewrite (expression_exact _ _ _ _ _ _ _ H).
  - rewrite (index_exact _ _ _ (fun i => upward i n)). apply ex_iff_morphism. intro z.
    apply ex_iff_morphism. intro p. now rewrite (expression_exact _ _ _ _ _ _ _ H).
  - rewrite (index_exact _ _ _ (fun i => downward i n)). apply ex_iff_morphism. intro z.
    apply ex_iff_morphism. intro p. now rewrite (expression_exact _ _ _ _ _ _ _ H).
Qed.
Theorem target_exact : TargetExact.
Proof.
  unfold TargetExact. intros d owner R run env x a H. revert a.
  induction x as [ann i|ann y Y s|ann y Y fi|ann ys Y| |y Y ys T] using LValue_mut with
    (P0 := fun xs => forall aa, resolveTargets d owner run env xs = Done aa <-> ResolveAll d owner R env xs aa);
    intro a; cbn [resolveTarget resolveTargets Resolves ResolveAll];
    fold (resolveTarget d owner run env) (Resolves d owner R env).
  5: apply done_eq.
  5: { rewrite next_done. apply ex_iff_morphism. intro b. rewrite Y,next_done. apply same_left.
       apply ex_iff_morphism. intro tail. now rewrite T,done_eq. }
  all: rewrite next_done; apply ex_iff_morphism; intro l; rewrite require_done; apply same_left;
    rewrite next_done; apply ex_iff_morphism; intro b.
  - now rewrite destination_exact,done_eq.
  - rewrite Y,next_done. apply same_left. apply ex_iff_morphism. intro w.
    rewrite (window_exact _ _ _ _ _ _ _ H),next_done. apply same_left. apply ex_iff_morphism. intro u.
    now rewrite (region_exact _ _ _ _ _),done_eq.
  - rewrite Y,next_done. apply same_left. apply ex_iff_morphism. intro u. now rewrite field_exact,done_eq.
  - now rewrite Y,done_eq.
Qed.

Lemma located_read d t l w u v : shapeOf d t = Some l -> locate d t l w = Done u ->
  ValueFits l v -> project v u = selectValue d t v w.
Proof.
  intros L U F. destruct l as [p|r el],v as [x|xs]; try contradiction;
    cbn [locate] in U; cbn [selectValue].
  - destruct (dimension d (List.length (type_table d)) t) as [[r s]|]; [|discriminate].
    cbn [next require] in U |- *. destruct (bounds r w) as [[i j]| | | |]; try discriminate.
    injection U as <-. reflexivity.
  - rewrite L. destruct (bounds r w) as [[i j]| | | |]; try discriminate.
    injection U as <-. destruct w; reflexivity.
Qed.
Lemma field_read d fi u v : locateField d fi = Done u ->
  project v u = (take x <- packedValue v; memberValue d fi x).
Proof.
  unfold locateField,memberValue. destruct (table_lookup _ _ _) as [f|]; [|discriminate].
  cbn [next require]. destruct (packedAtb d (field_type f)); [|discriminate]. intros [= <-]. destruct v; reflexivity.
Qed.
Lemma address_fits env a v : readAddress env a = Done v -> ValueFits (addressLayout a) v.
Proof. destruct a; cbn [readAddress]; rewrite boundary; tauto. Qed.
Lemma resolved_shape d owner run env x a : resolveTarget d owner run env x = Done a ->
  shapeOf d (targetType x) = Some (addressLayout a).
Proof.
  destruct x; cbn [resolveTarget]; rewrite next_done; intros [shape [L E]];
    apply require_done in L; repeat (rewrite next_done in E; destruct E as [? [? E]]);
    injection E as <-; exact L.
Qed.
Theorem target_observation : TargetObservation.
Proof.
  unfold TargetObservation. intros d owner run env x. induction x as
    [ann i|ann y Y s|ann y Y fi|ann ys Y| |y Y ys T] using LValue_mut with
    (P0 := fun xs => forall aa, resolveTargets d owner run env xs = Done aa ->
      readAddresses env aa = runArgs d owner run env (targetViews xs));
    intros a E; cbn [resolveTarget resolveTargets] in E; cbn [targetView targetViews runExpr runArgs];
    fold (runExpr d owner run env) (runArgs d owner run env) (runWindow d owner run env).
  5: injection E as <-; reflexivity.
  5: { apply next_done in E. destruct E as [b [B E]]. apply next_done in E.
       destruct E as [bs [S [= <-]]]. cbn [readAddresses]. fold (readAddress env).
       now rewrite (Y b B),(T bs S). }
  all: apply next_done in E; destruct E as [l [L E]]; apply require_done in L;
    unfold targetType in L; cbn [targetView] in L; rewrite L; cbn [next require];
    apply next_done in E; destruct E as [b [B E]].
  - injection E as <-. apply destination_exact in B. destruct B as [row [D [S [_ K]]]].
    unfold runRead. rewrite D. cbn [next require]. rewrite S,K.
    cbn [readAddress addressLayout next require]. destruct (lookup env b) as [v|]; [|reflexivity].
    cbn [next fetch]. unfold checked. destruct (conforms l v) eqn:C; cbn [next]; now try rewrite C.
  - apply next_done in E. destruct E as [w [W E]]. apply next_done in E.
    destruct E as [u [U [= <-]]]. cbn [readAddress addressLayout next require].
    rewrite <- (Y b B), W. destruct (readAddress env b) eqn:V; try reflexivity.
    cbn [next]. pose proof (located_read _ _ _ _ _ _ (resolved_shape _ _ _ _ _ _ B) U
      (address_fits _ _ _ V)) as A.
    unfold targetType in A. rewrite A. reflexivity.
  - apply next_done in E. destruct E as [u [U [= <-]]]. cbn [readAddress addressLayout next require].
    rewrite <- (Y b B). destruct (readAddress env b) as [v| | | |]; try reflexivity.
    cbn [next]. rewrite (field_read _ _ _ _ U). destruct v; reflexivity.
  - injection E as <-. cbn [readAddress addressLayout next require]. now rewrite (Y b B).
Qed.
Theorem target_layout : TargetLayout.
Proof.
  unfold TargetLayout. intros d owner run env x a v l o U [_ W] E V.
  rewrite (target_observation _ _ _ _ _ _ E) in V. exact (typed_result _ _ _ _ _ _ _ U W V).
Qed.

Theorem trace_exact : TraceExact.
Proof.
  unfold TraceExact. induction a as [l k|l b IH u|l aa]; intros path lo n s;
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
Theorem separate_exact : SeparateExact.
Proof.
  unfold SeparateExact. induction ss as [|h t IH]; cbn [separateb Separate]; [tauto|].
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
Theorem packed_plan_exact : PackedPlanExact.
Proof.
  unfold PackedPlanExact, packedPlan. intros a ss. rewrite next_done. split.
  - intros [xs [S E]]. destruct (separateb xs) eqn:D; [|discriminate]. injection E as <-.
    split; [now apply segments_exact|now apply separate_exact].
  - intros [S D]. exists ss. rewrite segments_exact, (proj2 (separate_exact _) D). auto.
Qed.
