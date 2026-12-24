From Stdlib Require Import Lia.
Require Export Cyclith.Check.Access.
Require Import Cyclith.Activation.Proofs.Operands.
Require Import Cyclith.Activation.Exec.Value.
Require Import Cyclith.Activation.Exec.SzBits.
Require Import Cyclith.Activation.Exec.Operands.
Require Import Cyclith.Activation.Spec.Storage.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Exec.Address.
Require Import Cyclith.Activation.Exec.Eval.
Require Import Cyclith.Activation.Exec.Operators.
Require Import Cyclith.Activation.Exec.Statement.
Require Import Cyclith.Activation.Spec.Bits.
Require Import Cyclith.Activation.Proofs.BitLaws.
Import ListNotations.
Local Open Scope N_scope.

(* Changes are expressed in the same declaration-order linear coordinates as
   Access, not as an enumeration of all the bits of a memory. *)
Definition Changed (changes : list Span) i n :=
  exists s, In s changes /\ storage s = i /\ low s <= n < high s.
Definition Apart (changes observations : list Span) :=
  forall s t, In s changes -> In t observations -> ~ Overlaps s t.
Definition MayDiffer changes a n := match baseSpan a with
  | None => False
  | Some s => if frozen a then
      exists k, low s <= k < high s /\ Changed changes (storage s) k
    else Changed changes (storage s) (low s + n)
  end.

(* Both the constructor tree and every packed width are observable, including
   for ill-shaped values. This is stronger than merely preserving successful
   evaluation: checked failures and missing bindings must be preserved too. *)
Inductive ValueShape := BitsShape : positive -> ValueShape
  | ArrayShape : list ValueShape -> ValueShape.
Fixpoint valueShape v := match v with
  | VBits x => BitsShape (szWidth x)
  | VArray xs => ArrayShape (map valueShape xs) end.
Fixpoint valueLanes v : list bool := match v with
  | VBits x => toLSB (szValue x)
  | VArray xs => flat_map valueLanes xs end.

Record PartialView changes a v u : Prop := {
  view_shape : valueShape v = valueShape u;
  view_fits : forall l, ValueFits l v <-> ValueFits l u;
  view_lanes : forall n, ~ MayDiffer changes a n ->
    nth_error (valueLanes v) (N.to_nat n) = nth_error (valueLanes u) (N.to_nat n)
}.

Inductive ResultView {A B} (R : A -> B -> Prop) : Result A -> Result B -> Prop :=
  | ViewDone : forall a b, R a b -> ResultView R (Done a) (Done b)
  | ViewMissing : ResultView R Missing Missing
  | ViewInvalid : ResultView R Invalid Invalid
  | ViewUnsafe : ResultView R Unsafe Unsafe
  | ViewExhausted : ResultView R Exhausted Exhausted.

Lemma partial_refl changes a v : PartialView changes a v v.
Proof. constructor; intros; reflexivity. Qed.
Lemma result_refl {A} (R : A -> A -> Prop) : (forall v, R v v) ->
  forall r, ResultView R r r.
Proof. intros H []; constructor; auto. Qed.
Lemma result_view_next {A B C D} (R : A -> B -> Prop) (S : C -> D -> Prop)
  x y (f : A -> Result C) (g : B -> Result D) :
  ResultView R x y -> (forall a b, R a b -> ResultView S (f a) (g b)) ->
  ResultView S (next x f) (next y g).
Proof. intros H K. destruct H; cbn [next]; auto; constructor. Qed.
Lemma partial_checked changes a l v u : PartialView changes a v u ->
  ResultView (PartialView changes a) (checked l v) (checked l u).
Proof.
  intro V. unfold checked. destruct (conforms l v) eqn:E, (conforms l u) eqn:F;
    try (constructor; assumption); try constructor.
  - exfalso. apply conforms_exact in E. apply (view_fits _ _ _ _ V l) in E.
    apply conforms_exact in E. congruence.
  - exfalso. apply conforms_exact in F. apply (view_fits _ _ _ _ V l) in F.
    apply conforms_exact in F. congruence.
Qed.

Lemma apart_app changes xs ys : Apart changes (xs ++ ys) <->
  Apart changes xs /\ Apart changes ys.
Proof. unfold Apart. setoid_rewrite in_app_iff. firstorder. Qed.
Lemma apart_mono changes xs ys : (forall s, In s xs -> In s ys) ->
  Apart changes ys -> Apart changes xs.
Proof. unfold Apart. firstorder. Qed.
Lemma narrow_operands a t extra segment :
  operands (narrow a t extra segment) = operands a ++ extra.
Proof.
  unfold narrow. destruct a as [[s|] f ops]; destruct f; cbn; auto.
  destruct (segment tt) as [[i n|i|i n]| | | |]; destruct t as [[p|r l]|]; reflexivity.
Qed.
Lemma selectAccess_operands d a t s extra :
  operands (selectAccess d a t s extra) = operands a ++ extra.
Proof. apply narrow_operands. Qed.

(* Projection interface. All obligations concern values and selectors only;
   in particular none assumes a theorem about runExpr. The static-window
   premise can be discharged independently of this module. *)
Section ExpressionView.
Context (d : TypedDesign) (changes : list Span).
Context (value_extensionality : forall v u,
  valueShape v = valueShape u -> valueLanes v = valueLanes u -> v = u).

Lemma partial_equal a v u :
  (forall n, ~ MayDiffer changes a n) -> PartialView changes a v u -> v = u.
Proof.
  intros A V. apply value_extensionality; [exact (view_shape _ _ _ _ V)|].
  apply nth_error_ext. intro n.
  specialize (view_lanes _ _ _ _ V (N.of_nat n) (A _)) as H.
  now rewrite Nat2N.id in H.
Qed.

Lemma partial_plain xs v u : PartialView changes (plain xs) v u -> v = u.
Proof. apply partial_equal. cbn [MayDiffer plain]. tauto. Qed.

(* On an unfrozen focus, successful values have at most the focus width.
   This bound matters: a read of a malformed oversized value must not grant
   access to bits outside the statically computed span. *)
Definition BoundedView a v := match baseSpan a with
  | Some s => frozen a = false -> N.of_nat (List.length (valueLanes v)) <= high s - low s
  | None => True end.

Lemma apart_focus a : Apart changes (values a) ->
  forall s, baseSpan a = Some s ->
  forall k, low s <= k < high s -> ~ Changed changes (storage s) k.
Proof.
  intros A s E k K [t [T [S B]]]. apply (A t s T).
  - unfold values. rewrite E. now left.
  - unfold Overlaps. split; [exact S|]. split; lia.
Qed.

Lemma partial_disjoint a v u : Apart changes (values a) ->
  BoundedView a v -> PartialView changes a v u -> v = u.
Proof.
  intros A B V. apply value_extensionality; [exact (view_shape _ _ _ _ V)|].
  apply nth_error_ext. intro n.
  destruct (nth_error (valueLanes v) n) eqn:E.
  - assert (L : (n < List.length (valueLanes v))%nat).
    { apply nth_error_Some. congruence. }
    assert (M : ~ MayDiffer changes a (N.of_nat n)).
    { unfold MayDiffer. destruct (baseSpan a) as [s|] eqn:S; [|tauto].
      destruct (frozen a) eqn:F.
      - intros [k [K C]]. exact (apart_focus a A s S k K C).
      - unfold BoundedView in B. rewrite S in B. specialize (B F).
        apply (apart_focus a A s S (low s + N.of_nat n)); lia. }
    specialize (view_lanes _ _ _ _ V (N.of_nat n) M) as H.
    rewrite Nat2N.id, E in H. exact H.
  - assert (M : List.length (valueLanes v) = List.length (valueLanes u)).
    { (* Equal constructor/width shape gives equal flattened lengths, even
         when neither value conforms to its declared layout. *)
      clear E n A B.
      generalize (view_shape _ _ _ _ V). clear V.
      revert u. induction v as [x|xs IH] using Value_ind; intros u H.
      + destruct u as [y|ys]; cbn [valueShape] in H; try discriminate.
        injection H as W. cbn [valueLanes]. rewrite !toLSB_length. now rewrite W.
      + destruct u as [y|ys]; cbn [valueShape] in H; try discriminate.
        cbn [valueLanes]. revert ys H. induction xs as [|x xs I]; intros [|y ys] H;
          cbn in H; try discriminate; cbn; auto.
        injection H as X XS. rewrite !length_app. f_equal.
        * inversion IH; subst. auto.
        * apply I; [now inversion IH|now f_equal]. }
    apply nth_error_None in E. symmetry. apply nth_error_None. lia.
Qed.

End ExpressionView.

(* No expression-level semantic premise is hidden in these interfaces. They
   describe precisely the two value projections needed by the mutual proof. *)
Definition SelectProjection d changes := forall a t sel extra w v u,
  (forall region,
    (take l <- require (shapeOf d t);
     take static <- runWindow d (ne_head (design_roots d))
       (statementBody (runStmt d (ne_head (design_roots d))
         (List.length (function_table d) + 32)%nat)) emptyEnv sel;
     locate d t l static) = Done region ->
    (take l <- require (shapeOf d t); locate d t l w) = Done region) ->
  (exists l, shapeOf d t = Some l /\ ValueFits l v /\ ValueFits l u) ->
  PartialView changes a v u -> BoundedView a v -> BoundedView a u ->
  ResultView
    (fun x y => PartialView changes (selectAccess d a t sel extra) x y /\
      BoundedView (selectAccess d a t sel extra) x /\
      BoundedView (selectAccess d a t sel extra) y)
    (selectValue d t v w) (selectValue d t u w).

Definition MemberProjection d changes := forall a fi x y,
  PartialView changes a (VBits x) (VBits y) ->
  BoundedView a (VBits x) -> BoundedView a (VBits y) ->
  ResultView
    (fun v u =>
      PartialView changes (narrow a None [] (fun _ => locateField d fi)) v u /\
      BoundedView (narrow a None [] (fun _ => locateField d fi)) v /\
      BoundedView (narrow a None [] (fun _ => locateField d fi)) u)
    (memberValue d fi x) (memberValue d fi y).

(* This relation intentionally does not require equality at changed slots.
   Shape/presence are constrained only for observed symbols; unaffected
   instance bindings and all local bindings agree outright. *)
Record EnvView changes (observed : SymbolId -> Prop) e f : Prop := {
  env_view_locals : locals e = locals f;
  env_view_unchanged : forall i,
    (forall s, In s changes -> storage s <> i) ->
    lookup e (InstanceSlot i) = lookup f (InstanceSlot i);
  env_view_observed : forall i, observed i ->
    match lookup e (InstanceSlot i), lookup f (InstanceSlot i) with
    | None, None => True
    | Some v, Some u =>
      valueShape v = valueShape u /\
      (forall l, ValueFits l v <-> ValueFits l u) /\
      (forall n, ~ Changed changes i n ->
        nth_error (valueLanes v) (N.to_nat n) =
        nth_error (valueLanes u) (N.to_nat n))
    | _, _ => False end
}.

Lemma env_view_local changes observed e f i : EnvView changes observed e f ->
  lookup e (LocalSlot i) = lookup f (LocalSlot i).
Proof. intro V. cbn [lookup]. now rewrite (env_view_locals _ _ _ _ V). Qed.
