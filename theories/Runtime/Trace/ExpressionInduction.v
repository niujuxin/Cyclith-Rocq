From Stdlib Require Import Lia.
Require Export Cyclith.Runtime.Trace.ExpressionView.
Require Import Cyclith.Activation.Exec.Value
 Cyclith.Activation.Exec.SzBits
 Cyclith.Activation.Exec.Operands
 Cyclith.Activation.Exec.HMap
 Cyclith.Activation.Exec.Eval
 Cyclith.Activation.Exec.Address
 Cyclith.Activation.Exec.Operators
 Cyclith.Activation.Exec.Statement
 Cyclith.Activation.Spec.Storage
 Cyclith.Activation.Proofs.Operands.
Import ListNotations.
Local Open Scope N_scope.

Definition StaticWindowCompatible d t sel w := forall region,
  (take l <- require (shapeOf d t);
   take static <- runWindow d (ne_head (design_roots d))
     (statementBody (runStmt d (ne_head (design_roots d))
       (List.length (function_table d) + 32)%nat)) emptyEnv sel;
   locate d t l static) = Done region ->
  (take l <- require (shapeOf d t); locate d t l w) = Done region.

Definition ViewPair changes a v u := PartialView changes a v u /\
  BoundedView a v /\ BoundedView a u.

Definition TypedSelectProjection d changes := forall a t sel extra w v u,
  StaticWindowCompatible d t sel w ->
  (exists l, shapeOf d t = Some l /\ ValueFits l v /\ ValueFits l u) ->
  ViewPair changes a v u ->
  ResultView (ViewPair changes (selectAccess d a t sel extra))
    (selectValue d t v w) (selectValue d t u w).

Definition focusStorage a := option_map storage (baseSpan a).
Lemma narrow_storage a t extra segment :
  focusStorage (narrow a t extra segment) = focusStorage a.
Proof.
  unfold narrow, focusStorage. destruct a as [[s|] f ops]; destruct f; cbn; auto.
  destruct (segment tt) as [[i n|i|i n]| | | |]; destruct t as [[p|r l]|]; reflexivity.
Qed.

Section Induction.
Context (d : TypedDesign) (owner : InstanceId) (body : Runner)
  (e f : Env) (changes observations : list Span).
Context (value_extensionality : forall v u,
  valueShape v = valueShape u -> valueLanes v = valueLanes u -> v = u).
Context (apart_observations : Apart changes observations).
Context (select_projection : TypedSelectProjection d changes).
Context (member_projection : MemberProjection d changes).
Context (static_window_unique : forall t sel w,
  runWindow d owner body e sel = Done w -> StaticWindowCompatible d t sel w).
Context (read_view : forall i t l,
  (exists s, In s observations /\ storage s = i) -> shapeOf d t = Some l ->
  ResultView (ViewPair changes (Focus (Some (whole d i t)) false []))
    (runRead d owner e i l) (runRead d owner f i l)).

Definition Included xs := incl xs observations.
Definition Within a := Included (operands a) /\
  forall i, focusStorage a = Some i -> exists s, In s observations /\ storage s = i.

Lemma included_app xs ys : Included (xs ++ ys) <-> Included xs /\ Included ys.
Proof.
  unfold Included, incl. split.
  - intro H. split; intros s S; apply H; apply in_or_app; auto.
  - intros [X Y] s S. apply in_app_or in S. destruct S; auto.
Qed.
Lemma included_apart xs : Included xs -> Apart changes xs.
Proof. intro I. eapply apart_mono; eauto. Qed.
Lemma within_values a : Included (values a) -> Within a.
Proof.
  unfold Included, Within, focusStorage, values. destruct a as [[s|] b ops]; cbn.
  - intros H. split; [intros t T; apply H; now right|].
    intros i [= <-]. exists s. split; auto. apply H. now left.
  - intro H. split; [exact H|]. intros i E. discriminate.
Qed.
Lemma within_plain xs : Within (plain xs) -> Included xs.
Proof. intros [H _]. exact H. Qed.
Lemma within_narrow a t extra segment : Within (narrow a t extra segment) ->
  Within a /\ Included extra.
Proof.
  intros [O S]. rewrite narrow_operands, included_app in O. destruct O as [O X].
  split; auto. split; auto. intros i I. apply S. now rewrite narrow_storage.
Qed.
Lemma within_select a t sel extra : Within (selectAccess d a t sel extra) ->
  Within a /\ Included extra.
Proof. apply within_narrow. Qed.

Lemma pair_equal a v u : Included (values a) -> ViewPair changes a v u -> v = u.
Proof.
  intros I [V [B _]]. eapply partial_disjoint; eauto using included_apart.
Qed.
Lemma pair_refl_plain xs v : ViewPair changes (plain xs) v v.
Proof. split; [apply partial_refl|split; exact I]. Qed.
Lemma result_pair_equal a r s : Included (values a) ->
  ResultView (ViewPair changes a) r s -> r = s.
Proof. intros I H. destruct H; try reflexivity. f_equal. eapply pair_equal; eauto. Qed.
Lemma checked_pair a l v u : ViewPair changes a v u ->
  ResultView (ViewPair changes a) (checked l v) (checked l u).
Proof.
  intros [V [B C]]. pose proof (partial_checked changes a l v u V) as H.
  destruct (checked l v) eqn:E, (checked l u) eqn:F; inversion H; subst;
    try constructor.
  apply checked_done in E. apply checked_done in F. destruct E as [-> _], F as [-> _].
  split; [exact V|]. split; assumption.
Qed.
Lemma checked_result a l r s : ResultView (ViewPair changes a) r s ->
  ResultView (ViewPair changes a) (next r (checked l)) (next s (checked l)).
Proof. intro H. eapply result_view_next; [exact H|]. apply checked_pair. Qed.
Lemma plain_same xs l r :
  ResultView (ViewPair changes (plain xs)) (next r (checked l)) (next r (checked l)).
Proof. apply result_refl. apply pair_refl_plain. Qed.

Lemma runExpr_fits env x v : runExpr d owner body env x = Done v ->
  exists l, shapeOf d (exprType x) = Some l /\ ValueFits l v.
Proof.
  destruct x; cbn [runExpr]; fold (runExpr d owner body env)
    (runArgs d owner body env) (runWindow d owner body env);
    destruct (shapeOf d _) as [l|] eqn:S; cbn [require next]; try discriminate;
    rewrite next_done; intros [u [_ C]]; apply checked_done in C;
    destruct C as [-> C]; eauto.
Qed.

Theorem expression_view x : Within (access d x) ->
  ResultView (ViewPair changes (access d x))
    (runExpr d owner body e x) (runExpr d owner body f x).
Proof.
  induction x as [a c|a i|a cv x X|a op x X|a op x X y Y|a c C x X y Y|
    a xs S|a n x X|a x X sel S|a x X fi|a fn xs S|a op x X|a form pl xs S|
    |x X xs S|x X|r|x X n|x X n] using Expr_mut with
    (P0 := fun xs => Included (argumentReads d xs) ->
      runArgs d owner body e xs = runArgs d owner body f xs)
    (P1 := fun sel => Included (selectionReads d sel) ->
      runWindow d owner body e sel = runWindow d owner body f sel).
  14: { reflexivity. }
  14: {
    cbn [argumentReads]. rewrite included_app. intros [A B].
    cbn [runArgs]. fold (runExpr d owner body e) (runExpr d owner body f)
      (runArgs d owner body e) (runArgs d owner body f).
    rewrite (result_pair_equal _ _ _ A (X (within_values _ A))), (S B). reflexivity. }
  15: { reflexivity. }
  14-16: cbn [selectionReads]; intro A; cbn [runWindow];
    fold (runExpr d owner body e) (runExpr d owner body f);
    rewrite (result_pair_equal _ _ _ A (X (within_values _ A))); reflexivity.
  all: intro W.
  - cbn [runExpr access]. destruct (shapeOf d _) as [l|]; cbn [require next];
      [apply plain_same|constructor].
  - cbn [runExpr access] in *. change (ResultView
      (ViewPair changes (Focus (Some (whole d i (result_type a))) false []))
      (take l <- require (shapeOf d (result_type a)); take v <- runRead d owner e i l; checked l v)
      (take l <- require (shapeOf d (result_type a)); take v <- runRead d owner f i l; checked l v)).
    destruct (shapeOf d (result_type a)) as [l|] eqn:L;
      cbn [require next]; [|constructor]. apply checked_result. apply read_view; auto.
    apply (proj2 W i). reflexivity.
  - apply within_plain in W. cbn [access] in W.
    pose proof (result_pair_equal _ _ _ W (X (within_values _ W))) as E.
    cbn [runExpr access]. fold (runExpr d owner body e) (runExpr d owner body f).
    rewrite E. destruct (shapeOf d _) as [l|]; cbn [require next];
      [apply plain_same|constructor].
  - apply within_plain in W. cbn [access] in W.
    pose proof (result_pair_equal _ _ _ W (X (within_values _ W))) as E.
    cbn [runExpr access]. fold (runExpr d owner body e) (runExpr d owner body f).
    rewrite E. destruct (shapeOf d _) as [l|]; cbn [require next];
      [apply plain_same|constructor].
  - apply within_plain in W. apply included_app in W. destruct W as [A B].
    pose proof (result_pair_equal _ _ _ A (X (within_values _ A))) as E.
    pose proof (result_pair_equal _ _ _ B (Y (within_values _ B))) as F.
    cbn [runExpr access]. fold (runExpr d owner body e) (runExpr d owner body f).
    rewrite E,F. destruct (shapeOf d _) as [l|]; cbn [require next];
      [apply plain_same|constructor].
  - apply within_plain in W. rewrite !included_app in W. destruct W as [A [B D]].
    pose proof (result_pair_equal _ _ _ A (C (within_values _ A))) as E.
    pose proof (result_pair_equal _ _ _ B (X (within_values _ B))) as F.
    pose proof (result_pair_equal _ _ _ D (Y (within_values _ D))) as G.
    cbn [runExpr access]. fold (runExpr d owner body e) (runExpr d owner body f).
    rewrite E,F,G. destruct (shapeOf d _) as [l|]; cbn [require next];
      [apply plain_same|constructor].
  - apply within_plain in W. cbn [runExpr access].
    fold (runArgs d owner body e) (runArgs d owner body f). rewrite (S W).
    destruct (shapeOf d _) as [l|]; cbn [require next]; [apply plain_same|constructor].
  - apply within_plain in W.
    pose proof (result_pair_equal _ _ _ W (X (within_values _ W))) as E.
    cbn [runExpr access]. fold (runExpr d owner body e) (runExpr d owner body f).
    rewrite E. destruct (shapeOf d _) as [l|]; cbn [require next];
      [apply plain_same|constructor].
  - cbn [access] in W |- *. apply within_select in W. destruct W as [A B].
    specialize (X A). specialize (S B).
    cbn [runExpr exprType]. fold (runExpr d owner body e) (runExpr d owner body f)
      (runWindow d owner body e) (runWindow d owner body f).
    destruct (shapeOf d (exprType (ESelect a x sel))) as [l|]; cbn [require next]; [|constructor].
    apply checked_result.
    destruct (runExpr d owner body e x) as [v| | | |] eqn:EX,
      (runExpr d owner body f x) as [u| | | |] eqn:FX;
      inversion X; subst; cbn [next]; try constructor.
    match goal with H : ViewPair _ _ _ _ |- _ => rename H into V end. rewrite <- S.
    destruct (runWindow d owner body e sel) as [w| | | |] eqn:RW;
      cbn [next]; try constructor.
    apply select_projection; [now apply static_window_unique| |exact V].
    destruct (runExpr_fits e x v EX) as [lv [LV VF]],
      (runExpr_fits f x u FX) as [lu [LU UF]].
    rewrite LV in LU. inversion LU; subst. eauto.
  - cbn [access] in W |- *. apply within_narrow in W. destruct W as [A _].
    specialize (X A).
    cbn [runExpr exprType]. fold (runExpr d owner body e) (runExpr d owner body f).
    destruct (shapeOf d (exprType (EMember a x fi))) as [l|]; cbn [require next]; [|constructor].
    apply checked_result. eapply result_view_next; [exact X|].
    intros [v|vs] [u|us] V; destruct V as [V [B D]];
      try (pose proof (view_shape _ _ _ _ V) as H; discriminate H).
    + cbn [packedValue next]. apply member_projection; assumption.
    + cbn [packedValue next]. constructor.
  - apply within_plain in W. cbn [runExpr access].
    fold (runArgs d owner body e) (runArgs d owner body f). rewrite (S W).
    destruct (shapeOf d _) as [l|]; cbn [require next]; [apply plain_same|constructor].
  - apply within_plain in W.
    pose proof (result_pair_equal _ _ _ W (X (within_values _ W))) as E.
    cbn [runExpr access]. fold (runExpr d owner body e) (runExpr d owner body f).
    rewrite E. destruct (shapeOf d _) as [l|]; cbn [require next];
      [apply plain_same|constructor].
  - apply within_plain in W. cbn [runExpr access].
    fold (runArgs d owner body e) (runArgs d owner body f). rewrite (S W).
    destruct (shapeOf d _) as [l|]; cbn [require next]; [apply plain_same|constructor].
Qed.

Theorem runExpr_view_equal x : Included (reads d x) ->
  runExpr d owner body e x = runExpr d owner body f x.
Proof.
  intro A. apply (result_pair_equal (access d x)); [exact A|].
  apply expression_view. now apply within_values.
Qed.

Theorem runArgs_view_equal xs : Included (argumentReads d xs) ->
  runArgs d owner body e xs = runArgs d owner body f xs.
Proof.
  induction xs as [|x xs IH]; [reflexivity|].
  cbn [argumentReads]. rewrite included_app. intros [A B].
  cbn [runArgs]. fold (runExpr d owner body e) (runExpr d owner body f)
    (runArgs d owner body e) (runArgs d owner body f).
  rewrite (runExpr_view_equal x A), (IH B). reflexivity.
Qed.

Theorem runWindow_view_equal sel : Included (selectionReads d sel) ->
  runWindow d owner body e sel = runWindow d owner body f sel.
Proof.
  destruct sel; cbn [selectionReads]; intro A; cbn [runWindow];
    fold (runExpr d owner body e) (runExpr d owner body f);
    try reflexivity; rewrite (runExpr_view_equal _ A); reflexivity.
Qed.

Lemma included_flat_map_map {A B C} (h : B -> list C) (g : A -> B) xs :
  flat_map h (map g xs) = flat_map (fun x => h (g x)) xs.
Proof. induction xs; cbn; congruence. Qed.

Lemma indices_select a x sel :
  indices d (LSelect a x sel) = flat_map
    (fun focus => operands focus ++ selectionReads d sel) (targets d x).
Proof.
  unfold indices. cbn [targets]. rewrite included_flat_map_map.
  apply flat_map_ext. intro focus. apply selectAccess_operands.
Qed.
Lemma indices_member a x fi : indices d (LMember a x fi) = indices d x.
Proof.
  unfold indices. cbn [targets]. rewrite included_flat_map_map.
  apply flat_map_ext. intro focus. rewrite narrow_operands, app_nil_r. reflexivity.
Qed.
(* Empty concatenations have no Access entries. Therefore selection of an
   empty concatenation needs a separate syntactic exclusion (normally supplied
   by target well-formedness), even though expression induction needs no WF. *)
Fixpoint TargetSupported x : Prop := match x with
  | LSymbol _ _ => True
  | LSelect _ x _ => targets d x <> [] /\ TargetSupported x
  | LMember _ x _ => TargetSupported x
  | LConcat _ xs => TargetsSupported xs end
with TargetsSupported xs : Prop := match xs with
  | LNil => True
  | LCons x xs => TargetSupported x /\ TargetsSupported xs end.

Lemma included_select_indices a x sel : Included (indices d (LSelect a x sel)) ->
  Included (indices d x) /\ (targets d x <> [] -> Included (selectionReads d sel)).
Proof.
  rewrite indices_select. unfold Included, indices, incl.
  intro H. split.
  - intros s S. apply in_flat_map in S. destruct S as [focus [F O]].
    apply H. apply in_flat_map. exists focus. split; auto. apply in_or_app. auto.
  - destruct (targets d x) as [|focus rest] eqn:T; [contradiction|].
    intros _ s S. apply H. apply in_flat_map. exists focus. split; [now left|].
    apply in_or_app. auto.
Qed.

Theorem resolveTarget_view_equal x : TargetSupported x -> Included (indices d x) ->
  resolveTarget d owner body e x = resolveTarget d owner body f x.
Proof.
  induction x as [a i|a x X sel|a x X fi|a xs S| |x X xs S]
    using LValue_mut with
    (P0 := fun xs => TargetsSupported xs -> Included (flat_map operands (targetList d xs)) ->
      resolveTargets d owner body e xs = resolveTargets d owner body f xs).
  - reflexivity.
  - cbn [TargetSupported]. intros [N T] I.
    apply included_select_indices in I. destruct I as [A B].
    cbn [resolveTarget]. fold (resolveTarget d owner body e) (resolveTarget d owner body f)
      (runWindow d owner body e) (runWindow d owner body f).
    rewrite (X T A), (runWindow_view_equal sel (B N)). reflexivity.
  - cbn [TargetSupported]. intros T I. rewrite indices_member in I.
    cbn [resolveTarget]. fold (resolveTarget d owner body e) (resolveTarget d owner body f).
    rewrite (X T I). reflexivity.
  - cbn [TargetSupported indices targets]. intros T I.
    cbn [resolveTarget]. fold (resolveTargets d owner body e) (resolveTargets d owner body f).
    rewrite (S T I). reflexivity.
  - reflexivity.
  - cbn [TargetsSupported targetList]. rewrite flat_map_app, included_app.
    intros [T U] [A B]. cbn [resolveTargets].
    fold (resolveTarget d owner body e) (resolveTarget d owner body f)
      (resolveTargets d owner body e) (resolveTargets d owner body f).
    rewrite (X T A), (S U B). reflexivity.
Qed.

End Induction.

(* Typing alone rules out the empty-concatenation selector corner case.
   Prove nonemptiness simultaneously: concat widths are strictly positive,
   while an empty flattened target sequence has width zero. *)
Require Import Cyclith.Check.Core.CoreWF.
Section TargetTyping.
Context (d : TypedDesign).

Lemma typed_target_supported x : forall l,
  WFExpr d (targetView x) l -> TargetSupported d x /\ targets d x <> [].
Proof.
  induction x as [a i|a x X sel|a x X fi|a xs S| |x X xs S]
    using LValue_mut with
    (P0 := fun xs => forall w, SeqWidth d (targetViews xs) w ->
      TargetsSupported d xs /\ (targetList d xs = [] -> w = 0%N)).
  - intros l W. cbn [TargetSupported targets]. split; [exact I|discriminate].
  - intros l W. cbn [targetView WFExpr] in W.
    destruct W as [_ [_ [base [B _]]]]. destruct (X base B) as [T N].
    cbn [TargetSupported targets]. split; [auto|].
    intro E. apply map_eq_nil in E. contradiction.
  - intros [p|r el] W; cbn [targetView WFExpr] in W;
      destruct W as [_ W]; try contradiction.
    destruct W as [[q B] _]. destruct (X (Packed q) B) as [T N].
    cbn [TargetSupported targets]. split; [exact T|].
    intro E. apply map_eq_nil in E. contradiction.
  - intros [p|r el] W; cbn [targetView WFExpr] in W;
      destruct W as [_ W]; try contradiction.
    destruct W as [w [B E]]. destruct (S w B) as [T N].
    cbn [TargetSupported targets]. split; [exact T|].
    intro Z. specialize (N Z). unfold numeric, width in E. inversion E. lia.
  - intros w W. cbn [SeqWidth targetViews] in W.
    cbn [TargetsSupported targetList]. auto.
  - intros w W. cbn [targetViews SeqWidth] in W.
    destruct W as [q [n [B [R E]]]].
    destruct (X (Packed q) B) as [T N]. destruct (S n R) as [U _].
    cbn [TargetsSupported targetList]. split; [auto|].
    intro Z. apply app_eq_nil in Z. destruct Z as [Z _]. contradiction.
Qed.

Theorem WFTarget_TargetSupported owner x l :
  WFTarget d owner x l -> TargetSupported d x.
Proof. intros [_ W]. exact (proj1 (typed_target_supported x l W)). Qed.

Corollary WF_WFTarget_TargetSupported owner x l :
  WF d -> WFTarget d owner x l -> TargetSupported d x.
Proof. intros _ W. now apply (WFTarget_TargetSupported owner x l). Qed.

End TargetTyping.
