From Stdlib Require Import List.
From Cyclith.Runtime Require Import Comb.ConcreteComb Trace.Footprints.
From Cyclith Require Import Activation.Masked.MonoActivation Activation.Proofs.Operands.
Import ListNotations.

(* Checking footprints depends only on captured writes, not on the extra
   information in the second snapshot. No second evaluation of selectors. *)
Theorem checked_activation_growth d h p e f after bs ns :
  ContextualStorageLe d e f ->
  activateFootprintChecked d h p e = Done ((after,bs),ns) ->
  exists after', activateFootprintChecked d h p f = Done ((after',bs),ns) /\
    ContextualStorageLe d after after'.
Proof.
  intros L A. apply activateFootprintChecked_exact in A as [R C].
  destruct (contextual_activation_success d h p e f after bs ns L R) as [a [B M]].
  exists a. split; [apply activateFootprintChecked_exact; auto|exact M].
Qed.

Theorem processEffect_growth d path h p e f effect :
  ContextualStorageLe d e f -> processEffect d path h p e = Done effect ->
  processEffect d path h p f = Done effect.
Proof.
  unfold processEffect. intros L A. apply next_done in A as [[[after bs] ns] [R A]].
  destruct (checked_activation_growth _ _ _ _ _ _ _ _ L R) as [a [B _]].
  rewrite B. exact A.
Qed.

Lemma captureOutput_growth d parent h e f binding v :
  ContextualStorageLe d e f -> SuccessLe eq (captureOutput d parent h e binding v)
    (captureOutput d parent h f binding v).
Proof.
  intro L. destruct binding; cbn [captureOutput]; try apply success_equal.
  eapply success_bind; [apply observed_target; exact (contextualStorage_observe d e f L)|].
  intros a b ->. eapply success_bind; [apply success_equal|]. intros x y ->.
  eapply success_bind; [exact (contextualStorage_step d e f (ReplayStore b y) L)|].
  intros; apply success_equal.
Qed.

Definition NodeGrowth d a b := forall path,
  SuccessLe (ContextualStorageLe d) (partialNode path a) (partialNode path b).

(* External state is opaque: more known parent inputs do not grant any
   right to change the state passed to the imported transition function. *)
Definition OpaqueStable path child a b := forall node opaque,
  descend path (treeData a) = Some node -> HMap.child node child = Some opaque ->
  exists other, descend path (treeData b) = Some other /\ HMap.child other child = Some opaque.

Lemma readPartial_growth d e f k : ContextualStorageLe d e f ->
  SuccessLe eq (readPartial e k) (readPartial f k).
Proof. intro L. apply observation_demand. exact (contextualStorage_observe d e f L k). Qed.

Theorem inline_driver_growth d clocks boxes h driver a b :
  NodeGrowth d a b ->
  (forall parent child, driver_body driver <> ExternalDriver parent child) ->
  SuccessLe eq (runDriver d clocks boxes h driver a) (runDriver d clocks boxes h driver b).
Proof.
  intros G Inline. unfold runDriver. eapply success_bind; [apply G|].
  intros e f L. destruct (driver_body driver) as [owner item|id|parent child id binding|parent child id binding|parent child] eqn:Kind.
  - eapply success_bind; [apply observed_target; exact (contextualStorage_observe d e f L)|].
    intros x y ->. eapply success_bind; [apply contextual_expression; exact L|].
    intros v w ->. eapply success_bind; [exact (contextualStorage_step d e f (ReplayStore y w) L)|].
    intros; apply success_equal.
  - eapply success_bind; [apply success_equal|]. intros p q -> effect Run.
    exists effect. split; [eapply processEffect_growth; eauto|reflexivity].
  - eapply success_bind; [apply success_equal|]. intros p q ->.
    eapply success_bind; [apply success_equal|]. intros l m ->.
    eapply success_bind with (R:=eq).
    + destruct binding; try apply success_equal.
      * apply contextual_expression; exact L.
      * eapply success_bind; [apply G|]. intros; now apply contextual_expression.
    + intros v w ->. apply success_equal.
  - eapply success_bind; [apply success_equal|]. intros p q ->.
    eapply success_bind; [apply G|]. intros x y K.
    eapply success_bind; [exact (readPartial_growth d x y _ K)|]. intros v w ->.
    eapply success_bind; [apply captureOutput_growth; exact L|]. intros r s ->. apply success_equal.
  - exfalso. apply (Inline parent child). reflexivity.
Qed.

Lemma independent_growth {X Y} (f g : X -> Result Y) rows :
  (forall row, SuccessLe eq (f row) (g row)) ->
  SuccessLe eq (finishIndependent (map f rows)) (finishIndependent (map g rows)).
Proof.
  intros L ys R. exists ys. split; [|reflexivity].
  apply finishIndependent_done in R.
  apply finishIndependent_done. revert ys R.
  induction rows as [|x xs IH]; intros [|v vs] R; cbn in *; try discriminate; auto.
  injection R as V T. destruct (L x v V) as [w [W <-]]. now rewrite W, (IH vs T).
Qed.

Lemma external_input_growth d parent child h a b e supplied row :
  ContextualStorageLe d a b ->
  SuccessLe eq (maskedExternalInput d parent child h a e supplied row)
               (maskedExternalInput d parent child h b e supplied row).
Proof.
  intro L. unfold maskedExternalInput.
  eapply success_bind; [apply success_equal|]. intros q r ->.
  eapply success_bind; [apply success_equal|]. intros x y ->.
  eapply success_bind with (R:=eq); [|intros v w ->; apply success_equal].
  destruct y; try apply success_equal. apply contextual_expression; exact L.
Qed.
Lemma external_output_growth d parent h path a b e supplied outputs row :
  ContextualStorageLe d a b ->
  SuccessLe eq (maskedExternalOutput d parent h path a e supplied outputs row)
               (maskedExternalOutput d parent h path b e supplied outputs row).
Proof.
  intro L. unfold maskedExternalOutput.
  do 4 (eapply success_bind; [apply success_equal|]; intros ? ? ->).
  eapply success_bind; [apply captureOutput_growth; exact L|].
  intros result1 result2 ->. apply success_equal.
Qed.

Theorem external_call_growth d clocks boxes h parent child path a b :
  NodeGrowth d a b -> OpaqueStable path child a b ->
  SuccessLe eq (maskedExternalCall d clocks boxes h parent child path a)
               (maskedExternalCall d clocks boxes h parent child path b).
Proof.
  intros G Stable. unfold maskedExternalCall.
  eapply success_bind; [apply success_equal|]. intros p q ->.
  destruct (externalInterface d clocks child q); [|apply success_equal].
  eapply success_bind; [apply G|]. intros x y L.
  destruct (descend path (treeData a)) as [node|] eqn:N; cbn [require next];
    [|intros z Z; discriminate].
  destruct (HMap.child node child) as [opaque|] eqn:O; cbn [require next];
    [|intros z Z; discriminate].
  destruct (Stable node opaque N O) as [other [D C]].
  rewrite D. cbn [require next]. rewrite C. cbn [require next].
  eapply success_bind; [apply success_equal|]. intros i j ->.
  eapply success_bind; [apply independent_growth; intro; now apply external_input_growth|].
  intros u v ->. cbn zeta. eapply success_bind;
    [apply independent_growth; intro; now apply external_output_growth|].
  intros m n ->. apply success_equal.
Qed.

Theorem driver_growth d clocks boxes h driver a b :
  NodeGrowth d a b ->
  (forall parent child, driver_body driver = ExternalDriver parent child ->
    OpaqueStable (driver_path driver) child a b) ->
  SuccessLe eq (runDriver d clocks boxes h driver a) (runDriver d clocks boxes h driver b).
Proof.
  intros G Stable. destruct (driver_body driver) eqn:K;
    try (apply inline_driver_growth; [exact G|intros; rewrite K; discriminate]).
  unfold runDriver. rewrite K. eapply success_bind; [apply G|]. intros e f L.
  eapply success_bind; [apply external_call_growth; [exact G|eapply Stable; reflexivity]|].
  intros m n ->. apply success_equal.
Qed.
