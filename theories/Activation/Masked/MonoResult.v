From Stdlib Require Import List Bool FMapPositive Lia NArith ZArith.
Require Export Cyclith.Activation.Masked.MonoLayout.
Require Import Cyclith.Activation.Masked.LaneLaws.
Require Import Cyclith.Activation.Masked.StorageLaws.
Require Import Cyclith.Activation.Masked.Statement.
Require Import Cyclith.Activation.Proofs.Operands.
Require Import Cyclith.Activation.Proofs.StorageLaws.
Import ListNotations.

(* ---- Monotonicity of failures (Missing vs hard errors) under LayoutExtension ---- *)

Definition ResultLe {A} (R : A -> A -> Prop) (x y : Result A) : Prop :=
  x = Missing \/
  match x, y with
  | Done a, Done b => R a b
  | Invalid, Invalid => True
  | Unsafe, Unsafe => True
  | Exhausted, Exhausted => True
  | _, _ => False
  end.

Lemma resultLe_refl {A} (R : A -> A -> Prop) x :
  (forall a, R a a) -> ResultLe R x x.
Proof.
  intro HR. destruct x; cbn [ResultLe]; [right; apply HR | left; reflexivity | right; exact I | right; exact I | right; exact I].
Qed.

Lemma resultLe_eq_refl {A} (x : Result A) : ResultLe eq x x.
Proof. apply resultLe_refl; auto. Qed.

Lemma resultLe_missing {A} (R : A -> A -> Prop) y : ResultLe R Missing y.
Proof. left; reflexivity. Qed.

Lemma resultLe_trans {A} (R : A -> A -> Prop) x y z :
  (forall a b c, R a b -> R b c -> R a c) ->
  ResultLe R x y -> ResultLe R y z -> ResultLe R x z.
Proof.
  intros HT Hxy Hyz. destruct Hxy as [-> | Hxy]; [left; reflexivity|].
  destruct Hyz as [-> | Hyz].
  - destruct x; cbn in Hxy; try contradiction; left; reflexivity.
  - destruct x, y, z; cbn in Hxy, Hyz |- *; try contradiction;
      try (left; reflexivity); try (right; exact I).
    right. exact (HT _ _ _ Hxy Hyz).
Qed.

Lemma resultLe_bind {A B} (R : A -> A -> Prop) (S : B -> B -> Prop)
    (x y : Result A) (k l : A -> Result B) :
  ResultLe R x y ->
  (forall a b, R a b -> ResultLe S (k a) (l b)) ->
  ResultLe S (next x k) (next y l).
Proof.
  intros [-> | H] K; [left; reflexivity|].
  destruct x, y; cbn in H |- *; try contradiction;
    try (left; reflexivity); try (right; exact I).
  exact (K _ _ H).
Qed.

Lemma resultLe_done_inv {A} (R : A -> A -> Prop) x b :
  ResultLe R x (Done b) -> x = Missing \/ exists a, x = Done a /\ R a b.
Proof.
  intros [-> | H]; [left; reflexivity|].
  destruct x; cbn in H; try contradiction. right; eauto.
Qed.

(* ---- ValueLaneLe helper lemmas ---- *)

Definition PartialLaneLe (p q : PartialValue) : Prop :=
  ValueLaneLe (partialPayload p) (knownMask p) (partialPayload q) (knownMask q).

Lemma partialLaneLe_refl p : PartialLaneLe p p.
Proof. apply valueLaneLe_refl. Qed.

Lemma valueLaneLe_length_eq as1 as2 m1 m2 off :
  (fix go (l1 l2 : list Value) (o : N) : Prop :=
    match l1, l2 with
    | [], [] => True
    | a :: t1, b :: t2 =>
        ValueLaneLe a (N.shiftr m1 o) b (N.shiftr m2 o) /\
        go t1 t2 (o + valueWidth a)%N
    | _, _ => False
    end) as1 as2 off ->
  List.length as1 = List.length as2.
Proof.
  revert as2 off. induction as1 as [|a t1 IH]; intros [|b t2] off H;
    cbn in H |- *; try contradiction; auto.
  destruct H as [_ Ht]. f_equal. exact (IH _ _ Ht).
Qed.

Lemma valueLaneLe_demand_result p q :
  PartialLaneLe p q -> ResultLe eq (demand p) (demand q).
Proof.
  destruct p as [v1 m1], q as [v2 m2]. intro H. cbn in H.
  unfold demand. cbn [partialPayload knownMask].
  destruct (fullyKnown (mkPartialValue v1 m1)) eqn:Fp.
  - destruct (valueLaneLe_fullyKnown v1 m1 v2 m2 H Fp) as [Fq Eq].
    rewrite Fq, Eq. right. reflexivity.
  - left. reflexivity.
Qed.

Lemma valueLaneLe_checked_result l p q :
  PartialLaneLe p q ->
  ResultLe PartialLaneLe
    (take v <- checked l (partialPayload p); Done (mkPartialValue v (knownMask p)))
    (take v <- checked l (partialPayload q); Done (mkPartialValue v (knownMask q))).
Proof.
  intros H.
  assert (SameConf : conforms l (partialPayload p) = conforms l (partialPayload q)).
  { destruct p as [v1 m1], q as [v2 m2]. cbn [partialPayload knownMask] in H |- *.
    revert l v1 m1 v2 m2 H. induction l as [pi|r el IH]; intros [x|xs] m1 [y|ys] m2 H;
      cbn in H |- *; try contradiction; try reflexivity.
    - destruct H as [W _]. now rewrite W.
    - assert (Go : forall as1 as2 off,
        (fix go (l1 l2 : list Value) (o : N) : Prop :=
          match l1, l2 with
          | [], [] => True
          | a :: t1, b :: t2 =>
              ValueLaneLe a (N.shiftr m1 o) b (N.shiftr m2 o) /\
              go t1 t2 (o + valueWidth a)%N
          | _, _ => False
          end) as1 as2 off ->
        forallb (conforms el) as1 = forallb (conforms el) as2).
      { induction as1 as [|a t1 T]; intros [|b t2] off P; cbn in P |- *; try contradiction; auto.
        destruct P as [AB Pt]. rewrite (IH _ _ _ _ AB), (T _ _ Pt). reflexivity. }
      rewrite (valueLaneLe_length_eq xs ys m1 m2 0%N H).
      rewrite (Go xs ys 0%N H). reflexivity. }
  unfold checked. rewrite SameConf.
  destruct (conforms l (partialPayload q)); cbn [next]; [right; exact H|right; exact I].
Qed.

Lemma sliceBits_is_some_eq {n1 n2 : Z} lo w (b1 : bits n1) (b2 : bits n2) :
  n1 = n2 ->
  (match sliceBits lo w b1 with Some _ => true | None => false end) =
  (match sliceBits lo w b2 with Some _ => true | None => false end).
Proof.
  intros ->. unfold sliceBits.
  destruct ((0 <=? lo) && (lo + Z.pos w <=? n2))%Z; reflexivity.
Qed.

Lemma valueLaneLe_project_result p q u :
  PartialLaneLe p q ->
  ResultLe PartialLaneLe (partialProject p u) (partialProject q u).
Proof.
  intro H.
  destruct p as [v1 m1], q as [v2 m2].
  cbn [partialPayload knownMask] in H.
  assert (haveProj : forall r1,
    partialProject (mkPartialValue v1 m1) u = Done r1 ->
    exists r2, partialProject (mkPartialValue v2 m2) u = Done r2 /\ PartialLaneLe r1 r2).
  { intros r1 R1. destruct u as [lo n|i|i n].
    - exact (valueLaneLe_slice v1 m1 v2 m2 lo n H r1 R1).
    - exact (valueLaneLe_element v1 m1 v2 m2 i H r1 R1).
    - exact (valueLaneLe_arrayPart v1 m1 v2 m2 i n H r1 R1). }
  destruct (partialProject (mkPartialValue v1 m1) u) as [r1| | | |] eqn:R1.
  - destruct (haveProj r1 eq_refl) as [r2 [R2 Hr]]. rewrite R2. right. exact Hr.
  - left; reflexivity.
  - unfold partialProject in R1 |- *. cbn [partialPayload knownMask] in R1 |- *.
    destruct u as [lo n|i|i n]; destruct v1 as [x|xs], v2 as [y|ys];
      cbn in H, R1 |- *; try contradiction; try discriminate; try (right; exact I).
    + unfold extract in R1 |- *.
      pose proof (sliceBits_is_some_eq lo n (szValue x) (szValue y) (f_equal Z.pos (proj1 H))) as Hs.
      destruct (sliceBits lo n (szValue x)), (sliceBits lo n (szValue y));
        cbn [safe require next] in R1, Hs |- *; try discriminate; right; exact I.
    + pose proof (valueLaneLe_length_eq xs ys m1 m2 0%N H) as Len.
      destruct (nth_error xs i) eqn:E1; cbn [require next] in R1; try discriminate.
      destruct (nth_error ys i) eqn:E2; cbn [require next]; try (right; exact I).
      apply nth_error_None in E1.
      assert (i < List.length ys)%nat by (apply nth_error_Some; congruence). lia.
  - unfold partialProject in R1 |- *. cbn [partialPayload knownMask] in R1 |- *.
    destruct u as [lo n|i|i n]; destruct v1 as [x|xs], v2 as [y|ys];
      cbn in H, R1 |- *; try contradiction; try discriminate; try (right; exact I).
    + unfold extract in R1 |- *.
      pose proof (sliceBits_is_some_eq lo n (szValue x) (szValue y) (f_equal Z.pos (proj1 H))) as Hs.
      destruct (sliceBits lo n (szValue x)), (sliceBits lo n (szValue y));
        cbn [safe require next] in R1, Hs |- *; try discriminate; right; exact I.
    + destruct (nth_error xs i); cbn [require next] in R1; discriminate.
  - unfold partialProject in R1 |- *. cbn [partialPayload knownMask] in R1 |- *.
    destruct u as [lo n|i|i n]; destruct v1 as [x|xs], v2 as [y|ys];
      cbn in H, R1 |- *; try contradiction; try discriminate; try (right; exact I).
    + unfold extract in R1 |- *.
      pose proof (sliceBits_is_some_eq lo n (szValue x) (szValue y) (f_equal Z.pos (proj1 H))) as Hs.
      destruct (sliceBits lo n (szValue x)), (sliceBits lo n (szValue y));
        cbn [safe require next] in R1, Hs |- *; try discriminate; right; exact I.
    + destruct (nth_error xs i); cbn [require next] in R1; discriminate.
Qed.

Lemma valueLaneLe_selectBase_result rooted p q :
  PartialLaneLe p q ->
  ResultLe PartialLaneLe (selectBase rooted p) (selectBase rooted q).
Proof.
  intro H. destruct rooted; cbn [selectBase].
  - right. exact H.
  - eapply resultLe_bind; [exact (valueLaneLe_demand_result p q H)|].
    intros v w ->. right. exact (partialLaneLe_refl _).
Qed.

Lemma layoutExtension_lookup_result d e f k :
  LayoutExtension d e f ->
  ResultLe PartialLaneLe (fetch (partialLookup e k)) (fetch (partialLookup f k)).
Proof.
  intro H. specialize (H k). unfold SlotExtension in H.
  unfold partialLookup.
  destruct (lookup (partialData e) k) as [v1|] eqn:E1;
    destruct (lookup (partialData f) k) as [v2|] eqn:E2; cbn.
  - right. exact H.
  - contradiction.
  - left. reflexivity.
  - left. reflexivity.
Qed.

(* ---- Expressions ---- *)

Section Expressions.
Context (d : TypedDesign) (owner : InstanceId) (run : Runner) (e f : PartialEnv).
Context (extension : LayoutExtension d e f).

Ltac res_demand H :=
  repeat rewrite mono_next_assoc;
  match goal with
  | |- ResultLe _ (next ?rr (fun p => next (demand p) ?kk))
                  (next ?ss (fun q => next (demand q) ?ll)) =>
      rewrite <- (mono_next_assoc rr demand kk), <- (mono_next_assoc ss demand ll)
  end;
  eapply resultLe_bind;
  [eapply resultLe_bind; [exact H|intros ? ? PQ; exact (valueLaneLe_demand_result _ _ PQ)]|];
  let a := fresh "a" in let b := fresh "b" in intros a b <-; cbn [next].

Ltac res_common :=
  repeat rewrite mono_next_assoc;
  eapply resultLe_bind; [apply resultLe_eq_refl|];
  let a := fresh "a" in let b := fresh "b" in intros a b <-; cbn [next].

Theorem layoutExtension_evalPartial_result :
  (forall x, ResultLe PartialLaneLe (evalPartial d owner run e x) (evalPartial d owner run f x)) /\
  (forall xs, ResultLe eq (runArgs d owner run e xs) (runArgs d owner run f xs)) /\
  (forall s, ResultLe eq (runWindow d owner run e s) (runWindow d owner run f s)).
Proof.
  apply Expr_all_ind; intros; cbn [evalPartial runArgs runWindow];
  try match goal with |- context[require (shapeOf d ?t)] =>
    destruct (shapeOf d t) as [l|] eqn:SH; cbn [require next];
    [eapply resultLe_bind; [|intros p q PQ; exact (valueLaneLe_checked_result l p q PQ)]
    |right; exact I]
  end.
  - apply resultLe_refl; intro; apply partialLaneLe_refl.
  - destruct (table_lookup symbol_id_eq_dec symbol (symbol_table d)); cbn [require next];
      try (right; exact I).
    destruct (static_value s); cbn [next]; [apply resultLe_refl; intro; apply partialLaneLe_refl|].
    destruct (slotOf owner symbol s); cbn [require next];
      [exact (layoutExtension_lookup_result d e f _ extension)|right; exact I].
  - res_demand H; res_common; res_common; right; apply partialLaneLe_refl.
  - res_demand H; res_common; right; apply partialLaneLe_refl.
  - res_demand H; res_common.
    destruct (short op a0); cbn [next]; [right; apply partialLaneLe_refl|].
    res_common; res_demand H0; res_common; res_common; right; apply partialLaneLe_refl.
  - res_demand H; res_common; destruct (nonzero a0); assumption.
  - eapply resultLe_bind; [exact H|]; intros vs ws <-; apply resultLe_refl; intro; apply partialLaneLe_refl.
  - res_demand H; res_common; right; apply partialLaneLe_refl.
  - repeat rewrite mono_next_assoc.
    eapply resultLe_bind; [exact H|]. intros raw1 raw2 Hraw.
    eapply resultLe_bind; [exact (valueLaneLe_selectBase_result _ _ _ Hraw)|]. intros p1 p2 Hp.
    eapply resultLe_bind; [exact H0|]. intros w1 w2 <-.
    destruct (locate d (exprType base)
      (match shapeOf d (exprType base) with Some bl => bl | None => l end) w1);
      cbn [next];
      [exact (valueLaneLe_project_result _ _ _ Hp)
      |left; reflexivity
      |right; exact I
      |right; exact I
      |right; exact I].
  - repeat rewrite mono_next_assoc.
    eapply resultLe_bind; [exact H|]. intros raw1 raw2 Hraw.
    eapply resultLe_bind; [exact (valueLaneLe_selectBase_result _ _ _ Hraw)|]. intros p1 p2 Hp.
    destruct (locateField d field);
      cbn [next];
      [exact (valueLaneLe_project_result _ _ _ Hp)
      |left; reflexivity
      |right; exact I
      |right; exact I
      |right; exact I].
  - eapply resultLe_bind; [exact H|]; intros vs ws <-; apply resultLe_refl; intro; apply partialLaneLe_refl.
  - res_demand H; apply resultLe_refl; intro; apply partialLaneLe_refl.
  - eapply resultLe_bind; [exact H|]; intros vs ws <-; apply resultLe_refl; intro; apply partialLaneLe_refl.
  - right; reflexivity.
  - repeat rewrite mono_next_assoc;
    match goal with |- ResultLe _ (next ?rr (fun p => next (demand p) ?kk))
      (next ?ss (fun q => next (demand q) ?ll)) =>
      rewrite <- (mono_next_assoc rr demand kk), <- (mono_next_assoc ss demand ll) end;
    eapply resultLe_bind; [eapply resultLe_bind; [exact H|intros ? ? PQ; exact (valueLaneLe_demand_result _ _ PQ)]|];
    intros a b Hab; subst b; eapply resultLe_bind; [exact H0|]; intros vs ws Hws; subst ws; right; reflexivity.
  - res_demand H; apply resultLe_eq_refl.
  - right; reflexivity.
  - res_demand H; apply resultLe_eq_refl.
  - res_demand H; apply resultLe_eq_refl.
Qed.

Lemma layoutExtension_evalDemand_result x :
  ResultLe eq (evalDemand d owner run e x) (evalDemand d owner run f x).
Proof.
  unfold evalDemand.
  eapply resultLe_bind; [exact (proj1 layoutExtension_evalPartial_result x)|].
  intros p q PQ. exact (valueLaneLe_demand_result p q PQ).
Qed.

Lemma layoutExtension_target_result :
  (forall x, ResultLe eq (resolvePartialTarget d owner run e x) (resolvePartialTarget d owner run f x)) /\
  (forall xs, ResultLe eq (resolvePartialTargets d owner run e xs) (resolvePartialTargets d owner run f xs)).
Proof.
  apply LValue_all_ind; intros; cbn [resolvePartialTarget resolvePartialTargets];
  try match goal with |- context[require (shapeOf d ?t)] =>
    destruct (shapeOf d t); cbn [require next]; [|right; exact I] end.
  - apply resultLe_eq_refl.
  - eapply resultLe_bind; [exact H|]; intros a b Hab; subst b.
    eapply resultLe_bind; [exact (proj2 (proj2 layoutExtension_evalPartial_result) _)|];
      intros u v Huv; subst v.
    apply resultLe_eq_refl.
  - eapply resultLe_bind; [exact H|]; intros a b Hab; subst b; apply resultLe_eq_refl.
  - eapply resultLe_bind; [exact H|]; intros a b Hab; subst b; apply resultLe_eq_refl.
  - right; reflexivity.
  - eapply resultLe_bind; [exact H|]; intros a b Hab; subst b.
    eapply resultLe_bind; [exact H0|]; intros u v Huv; subst v; right; reflexivity.
Qed.

Lemma layoutExtension_readAddress_result :
  (forall a, ResultLe PartialLaneLe (readAddressPartial e a) (readAddressPartial f a)) /\
  (forall xs, ResultLe eq (readAddressesPartial e xs) (readAddressesPartial f xs)).
Proof.
  apply mono_addresses_all; intros; cbn [readAddressPartial readAddressesPartial].
  - eapply resultLe_bind; [exact (layoutExtension_lookup_result d e f _ extension)|].
    intros p q PQ. exact (valueLaneLe_checked_result _ p q PQ).
  - eapply resultLe_bind;
      [eapply resultLe_bind; [exact H|intros p q PQ; exact (valueLaneLe_project_result p q _ PQ)]|].
    intros p' q' PQ'. exact (valueLaneLe_checked_result _ p' q' PQ').
  - eapply resultLe_bind;
      [eapply resultLe_bind; [exact H|intros vs ws Hvs; subst ws;
        destruct (concatenate vs); cbn [require next]; [right; apply partialLaneLe_refl|right; exact I]]|].
    intros p q PQ. exact (valueLaneLe_checked_result _ p q PQ).
  - right; reflexivity.
  - res_demand H; eapply resultLe_bind; [exact H0|]; intros vs ws <-; right; reflexivity.
Qed.

Lemma layoutExtension_readAddress_masked_result a :
  ResultLe eq (readAddress e a) (readAddress f a).
Proof.
  unfold readAddress.
  eapply resultLe_bind; [exact (proj1 layoutExtension_readAddress_result a)|].
  intros p q PQ. exact (valueLaneLe_demand_result p q PQ).
Qed.

Lemma layoutExtension_cast_result cv old other :
  ResultLe eq old other -> ResultLe eq (castResult d cv old) (castResult d cv other).
Proof.
  intro O. unfold castResult. eapply resultLe_bind; [apply resultLe_eq_refl|].
  intros l ll Hl; subst ll. repeat rewrite mono_next_assoc.
  eapply resultLe_bind; [exact O|]. intros a b Hab; subst b. apply resultLe_eq_refl.
Qed.

Lemma layoutExtension_captured_result old other x :
  ResultLe eq old other -> ResultLe eq (runCaptured d old x) (runCaptured d other x).
Proof.
  intro O. induction x; cbn; [exact O|apply layoutExtension_cast_result; exact IHx].
Qed.

Lemma layoutExtension_compound_result old other ctx :
  ResultLe eq old other ->
  ResultLe eq (runCompound d owner run e old ctx) (runCompound d owner run f other ctx).
Proof.
  intro O. induction ctx; cbn [runCompound].
  - unfold atType. destruct (shapeOf d (result_type ann)); cbn [require next];
      try (right; exact I).
    repeat rewrite mono_next_assoc.
    eapply resultLe_bind; [apply layoutExtension_captured_result; exact O|]. intros a b Hab; subst b.
    destruct (packedValue a); cbn [next]; try (left; reflexivity); try (right; exact I).
    destruct (packedAtb d (inputType lhs)); cbn [require next]; try (left; reflexivity); try (right; exact I).
    repeat rewrite mono_next_assoc.
    eapply resultLe_bind; [exact (layoutExtension_evalDemand_result _)|]. intros a3 b3 H3; subst b3.
    apply resultLe_eq_refl.
  - apply layoutExtension_cast_result; exact IHctx.
Qed.

Lemma layoutExtension_rhs_result a rhs :
  ResultLe eq (runRhs d owner run e a rhs) (runRhs d owner run f a rhs).
Proof.
  destruct rhs; cbn [runRhs].
  - exact (layoutExtension_evalDemand_result _).
  - exact (layoutExtension_compound_result _ _ _ (layoutExtension_readAddress_masked_result a)).
Qed.

Lemma layoutExtension_capture_result s :
  ResultLe eq (capturePartialWrite d owner run e s) (capturePartialWrite d owner run f s).
Proof.
  destruct s; cbn [capturePartialWrite]; try (right; exact I).
  - eapply resultLe_bind; [exact (proj1 layoutExtension_target_result _)|]. intros a b Hab; subst b.
    eapply resultLe_bind; [exact (layoutExtension_rhs_result a _)|]. intros v w Hvw; subst w.
    right; reflexivity.
  - eapply resultLe_bind; [exact (proj1 layoutExtension_target_result _)|]. intros a b Hab; subst b.
    unfold runUpdate. eapply resultLe_bind;
      [eapply resultLe_bind; [exact (layoutExtension_readAddress_masked_result a)|intros v1 v2 Hv1; subst v2; apply resultLe_eq_refl]|].
    intros v w Hvw; subst w. apply resultLe_eq_refl.
Qed.

Lemma layoutExtension_label_result mode a l :
  ResultLe eq (runLabel d owner run e mode a l) (runLabel d owner run f mode a l).
Proof.
  destruct mode, l; cbn [runLabel]; try (right; reflexivity).
  eapply resultLe_bind; [exact (layoutExtension_evalDemand_result _)|].
  intros x y Hxy; subst y. apply resultLe_eq_refl.
Qed.

Lemma layoutExtension_item_result mode a ls :
  ResultLe eq (runItem d owner run e mode a ls) (runItem d owner run f mode a ls).
Proof.
  induction ls; cbn [runItem]; [right; reflexivity|].
  eapply resultLe_bind; [exact (layoutExtension_label_result mode a _)|].
  intros x y Hxy; subst y. destruct x; [right; reflexivity|exact IHls].
Qed.

Lemma layoutExtension_test_result selector t :
  ResultLe eq (runTest d owner run e selector t) (runTest d owner run f selector t).
Proof.
  destruct selector as [[mode a]|], t; cbn [runTest]; try (right; reflexivity).
  - exact (layoutExtension_item_result mode a _).
  - eapply resultLe_bind; [exact (layoutExtension_evalDemand_result _)|].
    intros x y Hxy; subst y. apply resultLe_eq_refl.
Qed.

Lemma layoutExtension_choice_result selector q xs fallback found :
  ResultLe eq
    (choosePartial d owner run e selector q xs fallback found)
    (choosePartial d owner run f selector q xs fallback found).
Proof.
  revert found. induction xs as [|[t s] xs IH]; intro found; cbn [choosePartial].
  - apply resultLe_eq_refl.
  - eapply resultLe_bind; [exact (layoutExtension_test_result selector t)|].
    intros x y Hxy; subst y. destruct x.
    + destruct (exclusive q); [destruct found; [apply resultLe_eq_refl|exact (IH (Some s))]|right; reflexivity].
    + exact (IH found).
Qed.

End Expressions.

(* ---- Storage writes: depositOne / deposit / store ---- *)

Lemma valueLaneLe_pathOffset v1 m1 v2 m2 p :
  ValueLaneLe v1 m1 v2 m2 -> pathOffset p v1 = pathOffset p v2.
Proof.
  revert v1 m1 v2 m2 p. fix IH 1.
  intros [x|xs] m1 [y|ys] m2 p H; cbn in H; try contradiction.
  - destruct p; reflexivity.
  - destruct p as [|i tail]; [reflexivity|].
    cbn [pathOffset].
    assert (Step : forall as1 as2 off k,
      (fix go (l1 l2 : list Value) (o : N) : Prop :=
        match l1, l2 with
        | [], [] => True
        | a :: t1, b :: t2 =>
            ValueLaneLe a (N.shiftr m1 o) b (N.shiftr m2 o) /\
            go t1 t2 (o + valueWidth a)%N
        | _, _ => False end) as1 as2 off ->
      (match nth_error as1 k with
       | Some x => option_map (fun n => (fold_right (fun v n => (valueWidth v + n)%N) 0%N (firstn k as1) + n)%N) (pathOffset tail x)
       | None => None end) =
      (match nth_error as2 k with
       | Some x => option_map (fun n => (fold_right (fun v n => (valueWidth v + n)%N) 0%N (firstn k as2) + n)%N) (pathOffset tail x)
       | None => None end)).
    { induction as1 as [|a t1 T]; intros [|b t2] off [|k] P; cbn in P |- *;
        try contradiction; auto.
      - destruct P as [AB _]. rewrite (IH _ _ _ _ tail AB). reflexivity.
      - destruct P as [AB Pt]. rewrite (valueLaneLe_width _ _ _ _ AB).
        specialize (T t2 (off + valueWidth a)%N k Pt).
        destruct (nth_error t1 k) as [v1'|]; destruct (nth_error t2 k) as [v2'|]; cbn in T |- *.
        + destruct (pathOffset tail v1'); destruct (pathOffset tail v2');
            cbn in T |- *; try discriminate; try reflexivity.
          injection T as Teq. f_equal. lia.
        + destruct (pathOffset tail v1'); cbn in T |- *; try discriminate; reflexivity.
        + destruct (pathOffset tail v2'); cbn in T |- *; try discriminate; reflexivity.
        + reflexivity. }
    exact (Step xs ys 0%N i H).
Qed.

Lemma valueLaneLe_leafAt_width v1 m1 v2 m2 p :
  ValueLaneLe v1 m1 v2 m2 ->
  match leafAt p v1, leafAt p v2 with
  | Some x1, Some x2 => szWidth x1 = szWidth x2
  | None, None => True
  | _, _ => False
  end.
Proof.
  revert v1 m1 v2 m2 p. fix IH 1.
  intros [x|xs] m1 [y|ys] m2 p H; cbn in H; try contradiction.
  - destruct p; cbn; [exact (proj1 H)|exact I].
  - destruct p as [|i tail]; cbn; [exact I|].
    assert (Step : forall as1 as2 off k,
      (fix go (l1 l2 : list Value) (o : N) : Prop :=
        match l1, l2 with
        | [], [] => True
        | a :: t1, b :: t2 =>
            ValueLaneLe a (N.shiftr m1 o) b (N.shiftr m2 o) /\
            go t1 t2 (o + valueWidth a)%N
        | _, _ => False end) as1 as2 off ->
      match match nth_error as1 k with Some x => leafAt tail x | None => None end,
            match nth_error as2 k with Some x => leafAt tail x | None => None end with
      | Some x1, Some x2 => szWidth x1 = szWidth x2
      | None, None => True
      | _, _ => False end).
    { induction as1 as [|a t1 T]; intros [|b t2] off [|k] P; cbn in P |- *;
        try contradiction; auto.
      - destruct P as [AB _]. exact (IH _ _ _ _ tail AB).
      - destruct P as [_ Pt]. exact (T _ _ _ Pt). }
    unfold leafAt. cbn [valueAt].
    destruct (nth_error xs i) as [x1|] eqn:E1; destruct (nth_error ys i) as [y1|] eqn:E2;
      pose proof (Step xs ys 0%N i H) as St; rewrite E1, E2 in St; exact St.
Qed.

Lemma valueLaneLe_replaceLeaf_same v1 m1 v2 m2 p y1 y2 :
  ValueLaneLe v1 m1 v2 m2 ->
  szWidth y1 = szWidth y2 ->
  match replaceLeaf p y1 v1, replaceLeaf p y2 v2 with
  | Some _, Some _ => True
  | None, None => True
  | _, _ => False
  end.
Proof.
  revert v1 m1 v2 m2 p. fix IH 1.
  intros [x|xs] m1 [y|ys] m2 p H Wy; cbn in H; try contradiction.
  - destruct p; cbn; auto.
    rewrite (proj1 H), Wy. destruct (Pos.eq_dec (szWidth y) (szWidth y2)); exact I.
  - destruct p as [|i tail]; cbn; auto.
    assert (Step : forall as1 as2 off k,
      (fix go (l1 l2 : list Value) (o : N) : Prop :=
        match l1, l2 with
        | [], [] => True
        | a :: t1, b :: t2 =>
            ValueLaneLe a (N.shiftr m1 o) b (N.shiftr m2 o) /\
            go t1 t2 (o + valueWidth a)%N
        | _, _ => False end) as1 as2 off ->
      match match nth_error as1 k with Some x => option_map (fun z => VArray (setNth k z as1)) (replaceLeaf tail y1 x) | None => None end,
            match nth_error as2 k with Some x => option_map (fun z => VArray (setNth k z as2)) (replaceLeaf tail y2 x) | None => None end with
      | Some _, Some _ => True
      | None, None => True
      | _, _ => False end).
    { induction as1 as [|a t1 T]; intros [|b t2] off [|k] P; cbn in P |- *;
        try contradiction; auto.
      - destruct P as [AB _]. specialize (IH _ _ _ _ tail AB Wy).
        destruct (replaceLeaf tail y1 a), (replaceLeaf tail y2 b); cbn; auto.
      - destruct P as [_ Pt]. specialize (T t2 (off + valueWidth a)%N k Pt).
        destruct (nth_error t1 k) as [a0|]; destruct (nth_error t2 k) as [b0|];
          cbn in T |- *; try exact T;
          try (destruct (replaceLeaf tail y1 a0); cbn in T |- *; exact T);
          try (destruct (replaceLeaf tail y2 b0); cbn in T |- *; exact T);
          try reflexivity.
        destruct (replaceLeaf tail y1 a0); destruct (replaceLeaf tail y2 b0); cbn in T |- *; auto. }
    cbn [replaceLeaf]. exact (Step xs ys 0%N i H).
Qed.

Lemma valueLaneLe_same_width l v1 v2 :
  conforms l v1 = true -> conforms l v2 = true -> valueWidth v1 = valueWidth v2.
Proof.
  revert v1 v2. induction l as [pi|r el IH]; intros [x|xs] [y|ys] C1 C2;
    cbn in C1, C2; try discriminate.
  - apply Pos.eqb_eq in C1. apply Pos.eqb_eq in C2. cbn. congruence.
  - apply andb_true_iff in C1 as [L1 F1]. apply andb_true_iff in C2 as [L2 F2].
    apply N.eqb_eq in L1. apply N.eqb_eq in L2.
    assert (Hlen : List.length xs = List.length ys) by lia.
    clear L1 L2. cbn [valueWidth]. revert ys F1 F2 Hlen.
    induction xs as [|a t1 T]; intros [|b t2] F1 F2 Hlen; cbn in *; try discriminate; try reflexivity.
    apply andb_true_iff in F1 as [A1 T1]. apply andb_true_iff in F2 as [A2 T2].
    rewrite (IH a b A1 A2), (T t2 T1 T2 ltac:(lia)). reflexivity.
Qed.

Lemma conforms_same_pathOffset l v1 v2 p :
  conforms l v1 = true -> conforms l v2 = true ->
  pathOffset p v1 = pathOffset p v2.
Proof.
  revert v1 v2 p. induction l as [pi|r el IH]; intros [x|xs] [y|ys] p C1 C2;
    cbn in C1, C2; try discriminate.
  - destruct p; reflexivity.
  - destruct p as [|i tail]; [reflexivity|].
    apply andb_true_iff in C1 as [L1 F1]. apply andb_true_iff in C2 as [L2 F2].
    apply N.eqb_eq in L1. apply N.eqb_eq in L2.
    assert (W : forall l1 l2,
      forallb (conforms el) l1 = true -> forallb (conforms el) l2 = true ->
      List.length l1 = List.length l2 ->
      fold_right (fun v n => (valueWidth v + n)%N) 0%N l1 =
      fold_right (fun v n => (valueWidth v + n)%N) 0%N l2).
    { induction l1 as [|a t1 T]; intros [|b t2] H1 H2 Hl; cbn in *; try discriminate; try reflexivity; try (exfalso; lia).
      apply andb_true_iff in H1 as [A1 T1]. apply andb_true_iff in H2 as [A2 T2].
      rewrite (valueLaneLe_same_width el a b A1 A2), (T t2 T1 T2 ltac:(lia)). reflexivity. }
    cbn [pathOffset].
    destruct (nth_error xs i) as [a|] eqn:E1; destruct (nth_error ys i) as [b|] eqn:E2.
    + rewrite forallb_forall in F1, F2.
      rewrite (IH a b tail (F1 _ (nth_error_In _ _ E1)) (F2 _ (nth_error_In _ _ E2))).
      rewrite (W (firstn i xs) (firstn i ys)).
      * reflexivity.
      * apply forallb_forall; intros z Z; exact (F1 z (eq_ind _ (In z) (in_or_app _ _ _ (or_introl Z)) _ (firstn_skipn i xs))).
      * apply forallb_forall; intros z Z; exact (F2 z (eq_ind _ (In z) (in_or_app _ _ _ (or_introl Z)) _ (firstn_skipn i ys))).
      * rewrite !length_firstn. f_equal. lia.
    + exfalso. assert (i < List.length xs)%nat by (apply nth_error_Some; congruence). apply nth_error_None in E2. lia.
    + exfalso. apply nth_error_None in E1. assert (i < List.length ys)%nat by (apply nth_error_Some; congruence). lia.
    + reflexivity.
Qed.

Lemma conforms_same_leafAt l v1 v2 p :
  conforms l v1 = true -> conforms l v2 = true ->
  match leafAt p v1, leafAt p v2 with
  | Some x1, Some x2 => szWidth x1 = szWidth x2
  | None, None => True
  | _, _ => False
  end.
Proof.
  revert v1 v2 p. induction l as [pi|r el IH]; intros [x|xs] [y|ys] p C1 C2;
    cbn in C1, C2; try discriminate.
  - destruct p; cbn; [apply Pos.eqb_eq in C1; apply Pos.eqb_eq in C2; congruence|exact I].
  - destruct p as [|i tail]; cbn; [exact I|].
    apply andb_true_iff in C1 as [L1 F1]. apply andb_true_iff in C2 as [L2 F2].
    apply N.eqb_eq in L1. apply N.eqb_eq in L2.
    destruct (nth_error xs i) as [a|] eqn:E1; destruct (nth_error ys i) as [b|] eqn:E2.
    + rewrite forallb_forall in F1, F2.
      unfold leafAt. cbn [valueAt]. rewrite E1, E2.
      exact (IH a b tail (F1 _ (nth_error_In _ _ E1)) (F2 _ (nth_error_In _ _ E2))).
    + exfalso. assert (i < List.length xs)%nat by (apply nth_error_Some; congruence). apply nth_error_None in E2. lia.
    + exfalso. apply nth_error_None in E1. assert (i < List.length ys)%nat by (apply nth_error_Some; congruence). lia.
    + unfold leafAt. cbn [valueAt]. rewrite E1, E2. exact I.
Qed.

Lemma conforms_replaceLeaf_same l v1 v2 p y1 y2 :
  conforms l v1 = true -> conforms l v2 = true ->
  szWidth y1 = szWidth y2 ->
  match replaceLeaf p y1 v1, replaceLeaf p y2 v2 with
  | Some _, Some _ => True
  | None, None => True
  | _, _ => False
  end.
Proof.
  revert v1 v2 p. induction l as [pi|r el IH]; intros [a|xs] [b|ys] p C1 C2 Wy;
    cbn in C1, C2; try discriminate.
  - destruct p; cbn; auto.
    apply Pos.eqb_eq in C1. apply Pos.eqb_eq in C2.
    rewrite C1, C2, Wy. destruct (Pos.eq_dec (packed_width pi) (szWidth y2)); exact I.
  - destruct p as [|i tail]; cbn; auto.
    apply andb_true_iff in C1 as [L1 F1]. apply andb_true_iff in C2 as [L2 F2].
    apply N.eqb_eq in L1. apply N.eqb_eq in L2.
    destruct (nth_error xs i) as [a0|] eqn:E1; destruct (nth_error ys i) as [b0|] eqn:E2.
    + rewrite forallb_forall in F1, F2.
      specialize (IH a0 b0 tail (F1 _ (nth_error_In _ _ E1)) (F2 _ (nth_error_In _ _ E2)) Wy).
      destruct (replaceLeaf tail y1 a0), (replaceLeaf tail y2 b0); cbn; auto.
    + exfalso. assert (i < List.length xs)%nat by (apply nth_error_Some; congruence). apply nth_error_None in E2. lia.
    + exfalso. apply nth_error_None in E1. assert (i < List.length ys)%nat by (apply nth_error_Some; congruence). lia.
    + exact I.
Qed.

Definition KeysDeclared d (e : PartialEnv) : Prop :=
  forall k v, lookup (partialData e) k = Some v ->
    exists decl l,
      table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d) = Some decl /\
      shapeOf d (symbol_type decl) = Some l.

Lemma allocateSlot_done_or_invalid d e k :
  (exists se, allocateSlot d e k = Done se) \/ allocateSlot d e k = Invalid.
Proof.
  unfold allocateSlot.
  destruct (lookup (partialData e) k); [left; eexists; reflexivity|].
  destruct (table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d));
    cbn [require next]; [|right; reflexivity].
  destruct (shapeOf d (symbol_type s)); cbn [require next];
    [left; eexists; reflexivity|right; reflexivity].
Qed.

Lemma allocateSlot_done_lookup d e k se :
  allocateSlot d e k = Done se ->
  exists v, lookup (partialData se) k = Some v.
Proof.
  unfold allocateSlot.
  destruct (lookup (partialData e) k) as [v|] eqn:E.
  - intro H; injection H as <-. exists v. exact E.
  - destruct (table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d));
      cbn [require next]; [|discriminate].
    destruct (shapeOf d (symbol_type s)); cbn [require next]; [|discriminate].
    intro H; injection H as <-. exists (zeroValue l).
    rewrite bindPartial_data, lookup_bind. reflexivity.
Qed.

Lemma depositOne_cases d e w :
  (exists e', depositOne d e w = Done e') \/
  depositOne d e w = Missing \/
  depositOne d e w = Invalid.
Proof.
  unfold depositOne.
  destruct (allocateSlot_done_or_invalid d e (slot (leaf (region w)))) as [[se Ae]|Ae];
    rewrite Ae; cbn [next]; [|right; right; reflexivity].
  destruct (allocateSlot_done_lookup d e _ se Ae) as [v1 Lv1].
  rewrite Lv1. cbn [fetch next].
  destruct (pathOffset (positions (leaf (region w))) v1);
    cbn [require next]; [|right; right; reflexivity].
  unfold Prepare.depositOne, readLeaf, writeLeaf.
  rewrite Lv1. cbn [fetch next].
  destruct (leafAt (positions (leaf (region w))) v1);
    cbn [fetch next]; [|right; left; reflexivity].
  destruct (Pos.eqb _ _ && _ && _); cbn [require next]; [|right; right; reflexivity].
  destruct (replaceLeaf _ _ _); cbn [option_map require fetch next];
    [rewrite lookup_bind; cbn [fetch next]; left; eexists; reflexivity
    |right; right; reflexivity].
Qed.

Lemma layoutExtension_depositOne_result d e f w :
  KeysDeclared d f ->
  LayoutExtension d e f ->
  ResultLe (LayoutExtension d) (depositOne d e w) (depositOne d f w).
Proof.
  intros Hdec Hab.
  destruct (depositOne_cases d e w) as [[e' De]|[De|De]].
  - rewrite De. destruct (layoutExtension_depositOne d e f w Hab e' De) as [f' [Df Hef]].
    rewrite Df. right. exact Hef.
  - rewrite De. left. reflexivity.
  - rewrite De. right.
    remember (region w) as s eqn:Hs. remember (slot (leaf s)) as k eqn:Hk.
    unfold depositOne in De |- *. rewrite <- Hs, <- Hk in De |- *.
    destruct (allocateSlot_done_or_invalid d e k) as [[se Ae]|Ae];
      destruct (allocateSlot_done_or_invalid d f k) as [[sf Af]|Af];
      rewrite Ae in De; rewrite Af; cbn [next] in De |- *.
    + assert (PoEq : exists v1 v2,
        lookup (partialData se) k = Some v1 /\
        lookup (partialData sf) k = Some v2 /\
        pathOffset (positions (leaf s)) v1 = pathOffset (positions (leaf s)) v2 /\
        (match leafAt (positions (leaf s)) v1, leafAt (positions (leaf s)) v2 with
         | Some x1, Some x2 => szWidth x1 = szWidth x2
         | None, None => True | _, _ => False end) /\
        (forall y1 y2, szWidth y1 = szWidth y2 ->
          match replaceLeaf (positions (leaf s)) y1 v1, replaceLeaf (positions (leaf s)) y2 v2 with
          | Some _, Some _ => True | None, None => True | _, _ => False end)).
      { specialize (Hab k). unfold SlotExtension in Hab.
        unfold allocateSlot in Ae, Af.
        destruct (lookup (partialData e) k) as [v1|] eqn:E1;
          destruct (lookup (partialData f) k) as [v2|] eqn:E2.
        - injection Ae as Hse. injection Af as Hsf.
          exists v1, v2. split; [rewrite <- Hse; exact E1|]. split; [rewrite <- Hsf; exact E2|].
          split; [exact (valueLaneLe_pathOffset _ _ _ _ _ Hab)|].
          split; [exact (valueLaneLe_leafAt_width _ _ _ _ _ Hab)|].
          intros y1 y2 Wy. exact (valueLaneLe_replaceLeaf_same _ _ _ _ _ y1 y2 Hab Wy).
        - contradiction.
        - destruct (table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d)) as [decl|] eqn:Td;
            cbn [require next] in Ae; try discriminate.
          destruct (shapeOf d (symbol_type decl)) as [l|] eqn:Sl;
            cbn [require next] in Ae; try discriminate.
          injection Ae as Hse. injection Af as Hsf.
          exists (zeroValue l), v2.
          split; [rewrite <- Hse, bindPartial_data, lookup_bind; reflexivity|].
          split; [rewrite <- Hsf; exact E2|].
          pose proof (zeroValue_conforms l) as Cz. pose proof (Hab decl l eq_refl Sl) as Cv2.
          split; [exact (conforms_same_pathOffset l _ _ _ Cz Cv2)|].
          split; [exact (conforms_same_leafAt l _ _ _ Cz Cv2)|].
          intros y1 y2 Wy. exact (conforms_replaceLeaf_same l _ _ _ y1 y2 Cz Cv2 Wy).
        - destruct (table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d)) as [decl|] eqn:Td;
            cbn [require next] in Ae, Af; try discriminate.
          destruct (shapeOf d (symbol_type decl)) as [l|] eqn:Sl;
            cbn [require next] in Ae, Af; try discriminate.
          injection Ae as Hse. injection Af as Hsf.
          exists (zeroValue l), (zeroValue l).
          split; [rewrite <- Hse, bindPartial_data, lookup_bind; reflexivity|].
          split; [rewrite <- Hsf, bindPartial_data, lookup_bind; reflexivity|].
          pose proof (zeroValue_conforms l) as Cz.
          split; [reflexivity|].
          split; [exact (conforms_same_leafAt l _ _ _ Cz Cz)|].
          intros y1 y2 Wy. exact (conforms_replaceLeaf_same l _ _ _ y1 y2 Cz Cz Wy). }
      destruct PoEq as [v1 [v2 [L1 [L2 [Po [Lf Rep]]]]]].
      rewrite L1 in De. rewrite L2. cbn [fetch next] in De |- *.
      rewrite Po in De.
      destruct (pathOffset (positions (leaf s)) v2) as [off|];
        cbn [require next] in De |- *; try reflexivity; try discriminate.
      unfold Prepare.depositOne, readLeaf, writeLeaf in De |- *.
      rewrite <- Hs, <- Hk in De |- *.
      rewrite L1 in De. rewrite L2.
      destruct (leafAt (positions (leaf s)) v1) as [x1|] eqn:E1;
        destruct (leafAt (positions (leaf s)) v2) as [x2|] eqn:E2;
        cbn [fetch next] in De |- *; try contradiction; try reflexivity; try discriminate.
      rewrite <- Lf.
      destruct (Pos.eqb (szWidth (payload w)) (spanWidth s) &&
                (0 <=? startBit s)%Z && (bitLimit s <=? Z.pos (szWidth x1))%Z) eqn:Cond;
        cbn [require next] in De |- *; try reflexivity; try discriminate.
      specialize (Rep (insertBits x1 (startBit s) (payload w)) (insertBits x2 (startBit s) (payload w)) Lf).
      destruct (replaceLeaf (positions (leaf s)) (insertBits x1 (startBit s) (payload w)) v1);
        destruct (replaceLeaf (positions (leaf s)) (insertBits x2 (startBit s) (payload w)) v2);
        cbn [option_map require fetch next] in De |- *; try contradiction; try reflexivity; try discriminate.
      rewrite lookup_bind in De. discriminate.
    + reflexivity.
    + exfalso. unfold allocateSlot in Ae, Af.
      specialize (Hab k). unfold SlotExtension in Hab.
      destruct (lookup (partialData e) k); [discriminate|].
      destruct (table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d)) eqn:Td;
        cbn [require next] in Ae; try discriminate.
      * destruct (shapeOf d (symbol_type s0)) eqn:Sl; cbn [require next] in Ae; try discriminate.
        destruct (lookup (partialData f) k) as [v2|] eqn:E2;
          [destruct (Hdec k v2 E2) as [decl [l [Td2 Sl2]]]; congruence
          |cbn [require next] in Af; rewrite Sl in Af; cbn [require next] in Af; discriminate].
      * destruct (lookup (partialData f) k) as [v2|] eqn:E2;
          [destruct (Hdec k v2 E2) as [decl [l [Td2 _]]]; congruence
          |cbn [require next] in Af; discriminate].
    + reflexivity.
Qed.

Local Lemma slot_eq_dec (a b : Slot) : {a = b} + {a <> b}.
Proof. decide equality; apply symbol_id_eq_dec. Qed.

Lemma keysDeclared_bind d e k v m :
  KeysDeclared d e ->
  (exists decl l,
    table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d) = Some decl /\
    shapeOf d (symbol_type decl) = Some l) ->
  KeysDeclared d (bindPartial e k v m).
Proof.
  intros H Hk k' v' Lk.
  destruct (slot_eq_dec k' k) as [->|Ne].
  - exact Hk.
  - rewrite bindPartial_data, lookup_other in Lk by (exact (not_eq_sym Ne)).
    exact (H k' v' Lk).
Qed.

Lemma keysDeclared_forget d e i :
  KeysDeclared d e -> KeysDeclared d (forgetPartial e i).
Proof.
  intros H k v Lk.
  destruct k as [s|s].
  - exact (H (InstanceSlot s) v Lk).
  - cbn [forgetPartial partialData forgetLocal lookup locals] in Lk.
    destruct (Pos.eq_dec (symbolKey s) (symbolKey i)) as [E|Ne].
    + rewrite E, PositiveMap.grs in Lk. discriminate.
    + rewrite PositiveMap.gro in Lk by congruence. exact (H (LocalSlot s) v Lk).
Qed.

Lemma keysDeclared_fresh d e :
  KeysDeclared d e -> KeysDeclared d (freshPartial e).
Proof.
  intros H k v Lk. destruct k as [s|s].
  - exact (H (InstanceSlot s) v Lk).
  - cbn [freshPartial partialData lookup locals] in Lk.
    rewrite PositiveMap.gempty in Lk. discriminate.
Qed.

Lemma keysDeclared_allocateSlot d e k se :
  KeysDeclared d e -> allocateSlot d e k = Done se -> KeysDeclared d se.
Proof.
  intros H A. unfold allocateSlot in A.
  destruct (lookup (partialData e) k); [injection A as <-; exact H|].
  destruct (table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d)) as [decl|] eqn:Td;
    cbn [require next] in A; try discriminate.
  destruct (shapeOf d (symbol_type decl)) as [l|] eqn:Sl;
    cbn [require next] in A; try discriminate.
  injection A as <-. apply keysDeclared_bind; [exact H|]. exists decl, l. auto.
Qed.

Lemma keysDeclared_depositOne d e w e' :
  KeysDeclared d e -> depositOne d e w = Done e' -> KeysDeclared d e'.
Proof.
  intros H D. unfold depositOne in D.
  destruct (allocateSlot d e (slot (leaf (region w)))) as [se| | | |] eqn:A;
    cbn [next] in D; try discriminate.
  pose proof (keysDeclared_allocateSlot d e _ se H A) as Hse.
  destruct (lookup (partialData se) (slot (leaf (region w)))) as [old|] eqn:Lo;
    cbn [fetch next] in D; try discriminate.
  destruct (pathOffset _ old); cbn [require next] in D; try discriminate.
  destruct (Prepare.depositOne (partialData se) w) as [after| | | |]; cbn [next] in D; try discriminate.
  destruct (lookup after (slot (leaf (region w)))) as [v|]; cbn [fetch next] in D; try discriminate.
  cbv zeta beta in D. injection D as <-. apply keysDeclared_bind; [exact Hse|]. exact (Hse _ _ Lo).
Qed.

Lemma keysDeclared_deposit d e ws e' :
  KeysDeclared d e -> deposit d e ws = Done e' -> KeysDeclared d e'.
Proof.
  revert e. induction ws as [|w ws IH]; intros e H D; cbn [deposit] in D.
  - injection D as <-. exact H.
  - destruct (depositOne d e w) as [mid| | | |] eqn:D1; cbn [next] in D; try discriminate.
    exact (IH mid (keysDeclared_depositOne d e w mid H D1) D).
Qed.

Lemma layoutExtension_deposit_result d e f ws :
  KeysDeclared d f ->
  LayoutExtension d e f ->
  ResultLe (LayoutExtension d) (deposit d e ws) (deposit d f ws).
Proof.
  revert e f. induction ws as [|w ws IH]; intros e f Hdec Hab; cbn [deposit].
  - right. exact Hab.
  - pose proof (layoutExtension_depositOne_result d e f w Hdec Hab) as H1.
    destruct (depositOne d e w) as [e1| | | |] eqn:De1;
      destruct (depositOne d f w) as [f1| | | |] eqn:Df1;
      destruct H1 as [H1|H1]; try discriminate;
      cbn [ResultLe next] in H1 |- *; try contradiction; try (left; reflexivity); try (right; exact I).
    exact (IH e1 f1 (keysDeclared_depositOne d f w f1 Hdec Df1) H1).
Qed.

Lemma layoutExtension_store_result d e f a v :
  KeysDeclared d f ->
  LayoutExtension d e f ->
  ResultLe (LayoutExtension d) (store d e a v) (store d f a v).
Proof.
  intros Hdec Hab. destruct a as [l k|l b u|l bs]; cbn [store].
  - destruct (checked l v) as [x| | | |] eqn:C; cbn [next]; try (left; reflexivity); try (right; exact I).
    right. unfold bindFull. apply layoutExtension_bind_same_mask. exact Hab.
  - destruct (prepare (Within l b u) v) as [ws| | | |] eqn:P; cbn [next]; try (left; reflexivity); try (right; exact I).
    exact (layoutExtension_deposit_result d e f ws Hdec Hab).
  - destruct (prepare (Joined l bs) v) as [ws| | | |] eqn:P; cbn [next]; try (left; reflexivity); try (right; exact I).
    exact (layoutExtension_deposit_result d e f ws Hdec Hab).
Qed.

(* ---- Statements & activate (carrying KeysDeclared d f through the induction) ---- *)

Lemma layoutExtension_visitPartial_result d dims j e f :
  KeysDeclared d f ->
  LayoutExtension d e f ->
  match visitPartial d dims j e, visitPartial d dims j f with
  | Some e', Some f' => KeysDeclared d f' /\ LayoutExtension d e' f'
  | None, None => True
  | _, _ => False
  end.
Proof.
  revert j e f. induction dims as [|dim tail IH]; intros j e f Hdec Hab; cbn [visitPartial]; auto.
  destruct (iterator_symbol dim) as [i|]; [|exact (IH j e f Hdec Hab)].
  destruct (table_lookup symbol_id_eq_dec i (symbol_table d)) as [decl|] eqn:Td; [|exact I].
  destruct (packedAtb d (symbol_type decl)) as [p|] eqn:Hp; [|exact I].
  apply IH.
  - apply keysDeclared_bind; [exact Hdec|]. exists decl, (Packed p).
    split; [exact Td|]. unfold packedAtb, shapeOf in Hp |- *.
    destruct (layoutOf d (List.length (type_table d)) (symbol_type decl)) as [[q|? ?]|]; try discriminate.
    injection Hp as ->. reflexivity.
  - unfold bindFull. apply layoutExtension_bind_same_mask. exact Hab.
Qed.

Definition AllSymbolsShaped d : Prop :=
  forall s decl, table_lookup symbol_id_eq_dec s (symbol_table d) = Some decl ->
    exists l, shapeOf d (symbol_type decl) = Some l.

Lemma layoutExtension_declare_result d owner run e f i init :
  AllSymbolsShaped d ->
  KeysDeclared d f ->
  LayoutExtension d e f ->
  ResultLe (fun a b => KeysDeclared d b /\ LayoutExtension d a b)
    (declareLocal d owner run e i init) (declareLocal d owner run f i init).
Proof.
  intros Hsh Hdec Hab. unfold declareLocal.
  destruct (table_lookup symbol_id_eq_dec i (symbol_table d)) as [s|] eqn:Td; cbn [require next];
    try (left; reflexivity); try (right; exact I).
  destruct (symbol_lifetime s).
  - destruct init; [right; exact I|right; auto].
  - pose proof (keysDeclared_forget d f i Hdec) as HdecF.
    pose proof (layoutExtension_forget d e f i Hab) as Hf.
    destruct init as [x|]; [|right; auto].
    eapply resultLe_bind; [exact (layoutExtension_evalDemand_result d owner run _ _ Hf x)|].
    intros v w <-. destruct (Hsh i s Td) as [l Sl].
    right. split.
    + apply keysDeclared_bind; [exact HdecF|]. exists s, l. auto.
    + unfold bindFull. apply layoutExtension_bind_same_mask. exact Hf.
Qed.

Lemma layoutExtension_forTest_result d owner run stop j e f :
  KeysDeclared d f ->
  LayoutExtension d e f ->
  ResultLe (fun o1 o2 => match o1, o2 with
    | Some a, Some b => KeysDeclared d b /\ LayoutExtension d a b
    | None, None => True | _, _ => False end)
    (forTest d owner run stop j e) (forTest d owner run stop j f).
Proof.
  intros Hdec Hab. unfold forTest. destruct stop as [x|]; [|right; auto].
  eapply resultLe_bind; [exact (layoutExtension_evalDemand_result d owner run e f Hab x)|].
  intros v w <-. eapply resultLe_bind; [apply resultLe_eq_refl|].
  intros a b <-. destruct (nonzero a); right; auto.
Qed.

Lemma layoutExtension_eachTest_result d dims j e f :
  KeysDeclared d f ->
  LayoutExtension d e f ->
  ResultLe (fun o1 o2 => match o1, o2 with
    | Some a, Some b => KeysDeclared d b /\ LayoutExtension d a b
    | None, None => True | _, _ => False end)
    (eachTest d dims j e) (eachTest d dims j f).
Proof.
  intros Hdec Hab. unfold eachTest. destruct (N.ltb j (visits dims)); [|right; exact I].
  pose proof (layoutExtension_visitPartial_result d dims j e f Hdec Hab) as Hv.
  destruct (visitPartial d dims j e), (visitPartial d dims j f);
    cbn [require next] in Hv |- *; try contradiction; try (left; reflexivity); right; auto.
Qed.

Lemma layoutExtension_repeatTest_result d count j e f :
  KeysDeclared d f ->
  LayoutExtension d e f ->
  ResultLe (fun o1 o2 => match o1, o2 with
    | Some a, Some b => KeysDeclared d b /\ LayoutExtension d a b
    | None, None => True | _, _ => False end)
    (repeatTest count j e) (repeatTest count j f).
Proof.
  intros Hdec Hab. unfold repeatTest. destruct (N.ltb j count); right; auto.
Qed.

Definition ExitPairLe d (r1 r2 : PartialExit * (Writes * Writes)) : Prop :=
  snd r1 = snd r2 /\
  match fst r1, fst r2 with
  | PReturned v1, PReturned v2 => v1 = v2
  | PFellThrough e1, PFellThrough e2 => KeysDeclared d e2 /\ LayoutExtension d e1 e2
  | _, _ => False
  end.

Lemma resultLe_followedBy {d a1 a2 b1 b2 e f} :
  KeysDeclared d f ->
  LayoutExtension d e f ->
  (forall e1 f1, KeysDeclared d f1 -> LayoutExtension d e1 f1 -> ResultLe (ExitPairLe d) (a1 e1) (a2 f1)) ->
  (forall e1 f1, KeysDeclared d f1 -> LayoutExtension d e1 f1 -> ResultLe (ExitPairLe d) (b1 e1) (b2 f1)) ->
  ResultLe (ExitPairLe d) (followedBy a1 b1 e) (followedBy a2 b2 f).
Proof.
  intros Hdec Hab Ha Hb. unfold followedBy.
  eapply resultLe_bind; [exact (Ha e f Hdec Hab)|].
  intros [x1 [bl1 nb1]] [x2 [bl2 nb2]] [L1 E1]. cbn [fst snd] in L1, E1.
  destruct x1 as [v1|m1], x2 as [v2|m2]; cbn in E1; try contradiction.
  - subst v2. right. split; [exact L1|reflexivity].
  - destruct E1 as [Hm2 Em].
    eapply resultLe_bind; [exact (Hb m1 m2 Hm2 Em)|].
    intros [y1 [bl1' nb1']] [y2 [bl2' nb2']] [L2 E2]. cbn [fst snd] in L2, E2.
    inversion L1; inversion L2; subst. right. split; [reflexivity|exact E2].
Qed.

Lemma resultLe_iterate {d test1 test2 body1 body2} :
  (forall j e f, KeysDeclared d f -> LayoutExtension d e f ->
    ResultLe (fun o1 o2 => match o1, o2 with
      | Some a, Some b => KeysDeclared d b /\ LayoutExtension d a b
      | None, None => True | _, _ => False end) (test1 j e) (test2 j f)) ->
  (forall e f, KeysDeclared d f -> LayoutExtension d e f -> ResultLe (ExitPairLe d) (body1 e) (body2 f)) ->
  forall n j e f, KeysDeclared d f -> LayoutExtension d e f ->
    ResultLe (ExitPairLe d) (iterate test1 body1 n j e) (iterate test2 body2 n j f).
Proof.
  intros Ht Hb. induction n as [|m IH]; intros j e f Hdec Hab; cbn [iterate].
  - eapply resultLe_bind; [exact (Ht j e f Hdec Hab)|].
    intros [m1|] [m2|] H; cbn in H; try contradiction.
    + right; exact I.
    + right; split; [reflexivity | exact (conj Hdec Hab)].
  - eapply resultLe_bind; [exact (Ht j e f Hdec Hab)|].
    intros [m1|] [m2|] H; cbn in H; try contradiction.
    + destruct H as [Hm2 Em]. exact (resultLe_followedBy Hm2 Em Hb (IH (N.succ j))).
    + right. split; [reflexivity | exact (conj Hdec Hab)].
Qed.

Lemma resultLe_runSeq {d a b xs} :
  (forall s e f, KeysDeclared d f -> LayoutExtension d e f ->
    ResultLe (ExitPairLe d) (a s e) (b s f)) ->
  forall e f, KeysDeclared d f -> LayoutExtension d e f ->
    ResultLe (ExitPairLe d) (runSeq a xs e) (runSeq b xs f).
Proof.
  intro Ha. induction xs as [|hd tl IH]; intros e f Hdec Hab; cbn [runSeq].
  - right; split; [reflexivity | exact (conj Hdec Hab)].
  - exact (resultLe_followedBy Hdec Hab (Ha hd) IH).
Qed.

Lemma slotOf_symbol owner s decl k :
  slotOf owner s decl = Some k -> slotSymbol k = s.
Proof.
  unfold slotOf.
  destruct (value_role decl), (symbol_owner decl), (symbol_lifetime decl);
    try discriminate;
    repeat match goal with |- context [instance_id_eq_dec ?a ?b] => destruct (instance_id_eq_dec a b) end;
    intro H; try discriminate; injection H as <-; reflexivity.
Qed.

Lemma targetRoot_declared d owner run e x l k :
  AllSymbolsShaped d ->
  resolvePartialTarget d owner run e x = Done (RootAt l k) ->
  exists decl l0,
    table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d) = Some decl /\
    shapeOf d (symbol_type decl) = Some l0.
Proof.
  intro Hsh. destruct x as [ann symbol | ann y sel | ann y fi | ann ys]; cbn [resolvePartialTarget]; intro H.
  - destruct (shapeOf d (targetType (LSymbol ann symbol))); cbn [require next] in H; try discriminate.
    unfold destination in H.
    destruct (table_lookup symbol_id_eq_dec symbol (symbol_table d)) as [decl|] eqn:Td;
      cbn [require next] in H; try discriminate.
    destruct (static_value decl); [cbn [next] in H; discriminate|].
    destruct (writableb (value_role decl)); [|cbn [next] in H; discriminate].
    destruct (slotOf owner symbol decl) as [k0|] eqn:So;
      cbn [require next] in H; try discriminate.
    injection H as <- <-. rewrite (slotOf_symbol _ _ _ _ So).
    destruct (Hsh symbol decl Td) as [l1 Sl1]. exists decl, l1. auto.
  - destruct (shapeOf d _); cbn [require next] in H; try discriminate.
    destruct (resolvePartialTarget d owner run e y); cbn [next] in H; try discriminate.
    destruct (runWindow d owner run e sel); cbn [next] in H; try discriminate.
    destruct (locate d _ _ _); cbn [require next] in H; discriminate.
  - destruct (shapeOf d _); cbn [require next] in H; try discriminate.
    destruct (resolvePartialTarget d owner run e y); cbn [next] in H; try discriminate.
    destruct (locateField d fi); cbn [require next] in H; discriminate.
  - destruct (shapeOf d _); cbn [require next] in H; try discriminate.
    match type of H with context [next ?r _] => destruct r; cbn [next] in H; discriminate end.
Qed.

Lemma layoutExtension_issueWrite_result d owner run s kind e f :
  AllSymbolsShaped d ->
  KeysDeclared d f ->
  LayoutExtension d e f ->
  ResultLe (ExitPairLe d)
    (issueWrite d owner run e s kind)
    (issueWrite d owner run f s kind).
Proof.
  intros Hsh Hdec Hab. unfold issueWrite.
  assert (Hcap : ResultLe (fun w1 w2 => w1 = w2 /\
      match w1 with (RootAt l k, _) =>
        exists decl l0, table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d) = Some decl /\
          shapeOf d (symbol_type decl) = Some l0 | _ => True end)
    (capturePartialWrite d owner run e s)
    (capturePartialWrite d owner run f s)).
  { pose proof (layoutExtension_capture_result d owner run e f Hab s) as Hc.
    destruct (capturePartialWrite d owner run e s) as [[a1 v1]| | | |] eqn:Ce;
      destruct (capturePartialWrite d owner run f s) as [[a2 v2]| | | |] eqn:Cf;
      destruct Hc as [Hc|Hc]; try discriminate;
      cbn [ResultLe] in Hc |- *; try contradiction; try (left; reflexivity); try (right; exact I).
    injection Hc as -> ->. right. split; [reflexivity|].
    destruct a2 as [l k| |]; auto.
    destruct s; cbn [capturePartialWrite] in Cf; try discriminate.
    - destruct (resolvePartialTarget d owner run f (assignment_target assignment)) as [a0| | | |] eqn:Rt;
        cbn [next] in Cf; try discriminate.
      destruct (runRhs d owner run f a0 (assignment_rhs assignment)); cbn [next] in Cf; try discriminate.
      injection Cf as Ha0 Hv0. subst a0. exact (targetRoot_declared d owner run f _ l k Hsh Rt).
    - destruct (resolvePartialTarget d owner run f target) as [a0| | | |] eqn:Rt;
        cbn [next] in Cf; try discriminate.
      destruct (runUpdate f a0 op); cbn [next] in Cf; try discriminate.
      injection Cf as Ha0 Hv0. subst a0. exact (targetRoot_declared d owner run f _ l k Hsh Rt). }
  eapply resultLe_bind; [exact Hcap|].
  intros [a1 v1] [a2 v2] [Heq Hroot]. injection Heq as <- <-.
  destruct kind.
  - assert (Hst_kd : ResultLe (fun e' f' => KeysDeclared d f' /\ LayoutExtension d e' f')
        (store d e a1 v1) (store d f a1 v1)).
    { pose proof (layoutExtension_store_result d e f a1 v1 Hdec Hab) as Hst.
      destruct (store d e a1 v1) as [e'| | | |] eqn:Se;
        destruct (store d f a1 v1) as [f'| | | |] eqn:Sf;
        destruct Hst as [Hst|Hst]; try discriminate;
        cbn [ResultLe] in Hst |- *; try contradiction; try (left; reflexivity); try (right; exact I).
      right. split; [|exact Hst].
      destruct a1 as [l k|l b u|l bs]; cbn [store] in Sf.
      + destruct (checked l v1); cbn [next] in Sf; try discriminate.
        injection Sf as <-. apply keysDeclared_bind; [exact Hdec|exact Hroot].
      + destruct (prepare (Within l b u) v1); cbn [next] in Sf; try discriminate.
        exact (keysDeclared_deposit d f _ f' Hdec Sf).
      + destruct (prepare (Joined l bs) v1); cbn [next] in Sf; try discriminate.
        exact (keysDeclared_deposit d f _ f' Hdec Sf). }
    eapply resultLe_bind; [exact Hst_kd|].
    intros e' f' [Hf' Hef']. right. split; [reflexivity | exact (conj Hf' Hef')].
  - right; split; [reflexivity | exact (conj Hdec Hab)].
Qed.

Theorem layoutExtension_runStmtPartial_result d owner :
  AllSymbolsShaped d ->
  forall height s e f,
    KeysDeclared d f ->
    LayoutExtension d e f ->
    ResultLe (ExitPairLe d) (runStmtPartial d owner height s e) (runStmtPartial d owner height s f).
Proof.
  intro Hsh.
  induction height as [|n IH]; intros s e f Hdec Hab; cbn [runStmtPartial].
  - right; exact I.
  - destruct s as [ann | ann sc nm xs | ann sym init | a | ann target op form conv
      | ann q cond yes no | ann mode q scrut arms
      | ann sc init stop steps loop | ann sc arr dims loop | ann count loop | ann value];
      cbn [execute].
    + right; split; [reflexivity | exact (conj Hdec Hab)].
    + exact (resultLe_runSeq IH e f Hdec Hab).
    + eapply resultLe_bind; [exact (layoutExtension_declare_result d owner _ e f sym init Hsh Hdec Hab)|].
      intros a b [Hdb Hab']. right; split; [reflexivity | exact (conj Hdb Hab')].
    + destruct (rhsFormb a); [|right; exact I].
      exact (layoutExtension_issueWrite_result d owner _ (SAssign a) (assignment_kind a) e f Hsh Hdec Hab).
    + exact (layoutExtension_issueWrite_result d owner _ (SIncDec ann target op form conv) Blocking e f Hsh Hdec Hab).
    + unfold branch.
      eapply resultLe_bind; [exact (layoutExtension_choice_result d owner _ e f Hab None q _ _ None)|].
      intros [s1|] [s2|] H; [injection H as <-; exact (IH s1 e f Hdec Hab) | discriminate | discriminate | right; split; [reflexivity | exact (conj Hdec Hab)]].
    + eapply resultLe_bind; [exact (layoutExtension_evalDemand_result d owner _ e f Hab scrut)|].
      intros v1 v2 <-. eapply resultLe_bind; [apply resultLe_eq_refl|].
      intros a1 a2 <-. unfold branch.
      eapply resultLe_bind; [exact (layoutExtension_choice_result d owner _ e f Hab (Some (mode, a1)) q _ _ None)|].
      intros [s1|] [s2|] H; [injection H as <-; exact (IH s1 e f Hdec Hab) | discriminate | discriminate | right; split; [reflexivity | exact (conj Hdec Hab)]].
    + apply (resultLe_followedBy Hdec Hab).
      * exact (resultLe_runSeq IH).
      * exact (resultLe_iterate
          (layoutExtension_forTest_result d owner _ stop)
          (fun ea fb Hdf Hef => resultLe_followedBy Hdf Hef (IH loop) (resultLe_runSeq IH)) n 0%N).
    + exact (resultLe_iterate (layoutExtension_eachTest_result d dims) (IH loop) n 0%N e f Hdec Hab).
    + eapply resultLe_bind; [exact (layoutExtension_evalDemand_result d owner _ e f Hab count)|].
      intros v1 v2 <-. eapply resultLe_bind; [apply resultLe_eq_refl|].
      intros c1 c2 <-. exact (resultLe_iterate (layoutExtension_repeatTest_result d (Z.to_N c1)) (IH loop) n 0%N e f Hdec Hab).
    + destruct value as [x|]; [|right; exact I].
      eapply resultLe_bind; [exact (layoutExtension_evalDemand_result d owner _ e f Hab x)|].
      intros v1 v2 <-. right; split; [reflexivity|reflexivity].
Qed.

Theorem layoutExtension_activate_result d height proc e f :
  AllSymbolsShaped d ->
  KeysDeclared d f ->
  LayoutExtension d e f ->
  ResultLe (fun r1 r2 =>
    snd r1 = snd r2 /\
    snd (fst r1) = snd (fst r2) /\
    LayoutExtension d (fst (fst r1)) (fst (fst r2)))
    (activate d height proc e) (activate d height proc f).
Proof.
  intros Hsh Hdec Hab. unfold activate.
  eapply resultLe_bind;
    [exact (layoutExtension_runStmtPartial_result d (process_owner proc) Hsh height (process_body proc)
      (freshPartial e) (freshPartial f) (keysDeclared_fresh d f Hdec) (layoutExtension_fresh d e f Hab))|].
  intros [x1 [bl1 nb1]] [x2 [bl2 nb2]] [L E]. cbn [fst snd] in L, E.
  destruct x1 as [v1|m1], x2 as [v2|m2]; cbn in E; try contradiction.
  - right; exact I.
  - inversion L; subst. right. cbn [fst snd]. exact (conj eq_refl (conj eq_refl (proj2 E))).
Qed.

Corollary layoutExtension_activate_done_inv d height proc e f after bs ns :
  AllSymbolsShaped d ->
  KeysDeclared d f ->
  LayoutExtension d e f ->
  activate d height proc f = Done ((after, bs), ns) ->
  activate d height proc e = Missing \/
  exists after', activate d height proc e = Done ((after', bs), ns) /\
    LayoutExtension d after' after.
Proof.
  intros Hsh Hdec Hab Af.
  pose proof (layoutExtension_activate_result d height proc e f Hsh Hdec Hab) as Hle.
  rewrite Af in Hle.
  destruct (resultLe_done_inv _ _ _ Hle)
    as [Miss | [[[a' b'] n'] [Ae [Hn [Hb Ha]]]]].
  - left; exact Miss.
  - cbn [fst snd] in Hn, Hb, Ha. subst b' n'. right. eauto.
Qed.

Print Assumptions layoutExtension_evalPartial_result.
Print Assumptions layoutExtension_depositOne_result.
Print Assumptions layoutExtension_store_result.
Print Assumptions layoutExtension_runStmtPartial_result.
Print Assumptions layoutExtension_activate_result.
Print Assumptions layoutExtension_activate_done_inv.
