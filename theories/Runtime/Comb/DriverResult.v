From Stdlib Require Import List Bool FMapPositive.
From Cyclith.Activation.Masked Require Import MonoResult.
From Cyclith.Runtime.Comb Require Import ConcreteComb.
From Cyclith.Runtime.Trace Require Import Footprints.
Import ListNotations.

(* ---- Monotonicity of Missing vs hard errors for inline drivers ---- *)

Theorem activateFootprintChecked_result d height p e f :
  AllSymbolsShaped d ->
  KeysDeclared d f ->
  LayoutExtension d e f ->
  ResultLe (fun r1 r2 =>
    snd r1 = snd r2 /\
    snd (fst r1) = snd (fst r2) /\
    LayoutExtension d (fst (fst r1)) (fst (fst r2)))
    (activateFootprintChecked d height p e)
    (activateFootprintChecked d height p f).
Proof.
  intros Hsh Hdec Hab. unfold activateFootprintChecked.
  eapply resultLe_bind; [exact (layoutExtension_activate_result d height p e f Hsh Hdec Hab)|].
  intros [[a1 b1] n1] [[a2 b2] n2] [Hn [Hb Ha]]. cbn [fst snd] in Hn, Hb, Ha |- *.
  subst b2 n2.
  destruct (activationLogsCheck d p b1 n1); right; [exact (conj eq_refl (conj eq_refl Ha))|exact I].
Qed.

Theorem processEffect_result d path height p e f :
  AllSymbolsShaped d ->
  KeysDeclared d f ->
  LayoutExtension d e f ->
  ResultLe eq (processEffect d path height p e) (processEffect d path height p f).
Proof.
  intros Hsh Hdec Hab. unfold processEffect.
  eapply resultLe_bind; [exact (activateFootprintChecked_result d height p e f Hsh Hdec Hab)|].
  intros [[a1 b1] n1] [[a2 b2] n2] [Hn [Hb _]]. cbn [fst snd] in Hn, Hb.
  subst b2 n2. destruct n1; apply resultLe_eq_refl.
Qed.

Lemma captureOutput_result d parent height e f binding v :
  KeysDeclared d f ->
  LayoutExtension d e f ->
  ResultLe eq (captureOutput d parent height e binding v)
              (captureOutput d parent height f binding v).
Proof.
  intros Hdec Hab. destruct binding; cbn [captureOutput]; try apply resultLe_eq_refl.
  eapply resultLe_bind; [exact (proj1 (layoutExtension_target_result d parent _ e f Hab) target)|].
  intros a1 a2 Ha; subst a2.
  eapply resultLe_bind; [apply resultLe_eq_refl|].
  intros v1 v2 Hv; subst v2.
  eapply resultLe_bind; [exact (layoutExtension_store_result d e f a1 v1 Hdec Hab)|].
  intros e1 f1 _. right; reflexivity.
Qed.

(* Node-wise LayoutExtension + KeysDeclared between two PartialHMap snapshots. *)
Definition SnapshotLayoutExt d (a b : PartialHMap) : Prop :=
  forall path,
    match partialNode path a, partialNode path b with
    | Done e1, Done e2 => KeysDeclared d e2 /\ LayoutExtension d e1 e2
    | r1, r2 => r1 = r2
    end.

Lemma snapshotLayoutExt_result d a b path :
  SnapshotLayoutExt d a b ->
  ResultLe (fun e1 e2 => KeysDeclared d e2 /\ LayoutExtension d e1 e2)
    (partialNode path a) (partialNode path b).
Proof.
  intro H. specialize (H path).
  destruct (partialNode path a) as [e1| | | |];
    destruct (partialNode path b) as [e2| | | |];
    cbn [ResultLe] in H |- *; try discriminate; try (left; reflexivity); try (right; exact I).
  right; exact H.
Qed.

Theorem inline_driver_result_le d clocks boxes height driver a b :
  AllSymbolsShaped d ->
  SnapshotLayoutExt d a b ->
  (forall parent child, driver_body driver <> ExternalDriver parent child) ->
  ResultLe eq (runDriver d clocks boxes height driver a)
              (runDriver d clocks boxes height driver b).
Proof.
  intros Hsh Ext Inline. unfold runDriver.
  eapply resultLe_bind; [exact (snapshotLayoutExt_result d a b (driver_path driver) Ext)|].
  intros e f [Hdec Hab].
  destruct (driver_body driver) as [owner item|id|parent child id binding|parent child id binding|parent child].
  - eapply resultLe_bind; [exact (proj1 (layoutExtension_target_result d owner _ e f Hab) (continuous_target item))|].
    intros x y Hxy; subst y.
    eapply resultLe_bind; [exact (layoutExtension_evalDemand_result d owner _ e f Hab (continuous_value item))|].
    intros v w Hvw; subst w.
    eapply resultLe_bind; [exact (layoutExtension_store_result d e f x v Hdec Hab)|].
    intros e1 f1 _. right; reflexivity.
  - eapply resultLe_bind; [apply resultLe_eq_refl|].
    intros p q Hpq; subst q.
    exact (processEffect_result d (driver_path driver) height p e f Hsh Hdec Hab).
  - eapply resultLe_bind; [apply resultLe_eq_refl|]. intros p q Hpq; subst q.
    eapply resultLe_bind; [apply resultLe_eq_refl|]. intros l m Hlm; subst m.
    eapply resultLe_bind with (R := eq).
    + destruct binding; try apply resultLe_eq_refl.
      * exact (layoutExtension_evalDemand_result d parent _ e f Hab expr).
      * eapply resultLe_bind; [exact (snapshotLayoutExt_result d a b (driver_path driver ++ [child]) Ext)|].
        intros e' f' [_ Hef']. exact (layoutExtension_evalDemand_result d child _ e' f' Hef' expr).
    + intros v w Hvw; subst w. apply resultLe_eq_refl.
  - eapply resultLe_bind; [apply resultLe_eq_refl|]. intros p q Hpq; subst q.
    eapply resultLe_bind; [exact (snapshotLayoutExt_result d a b (driver_path driver ++ [child]) Ext)|].
    intros x y [_ Hxy].
    eapply resultLe_bind;
      [unfold readPartial;
       eapply resultLe_bind; [exact (layoutExtension_lookup_result d x y _ Hxy)|];
       intros p1 p2 Pp; exact (valueLaneLe_demand_result p1 p2 Pp)|].
    intros v w Hvw; subst w.
    eapply resultLe_bind; [exact (captureOutput_result d parent height e f binding v Hdec Hab)|].
    intros r1 r2 Hr; subst r2. right; reflexivity.
  - exfalso. apply (Inline parent child). reflexivity.
Qed.

Corollary inline_driver_done_inv d clocks boxes height driver a b eff :
  AllSymbolsShaped d ->
  SnapshotLayoutExt d a b ->
  (forall parent child, driver_body driver <> ExternalDriver parent child) ->
  runDriver d clocks boxes height driver b = Done eff ->
  runDriver d clocks boxes height driver a = Missing \/
  runDriver d clocks boxes height driver a = Done eff.
Proof.
  intros Hsh Ext Inline Rb.
  pose proof (inline_driver_result_le d clocks boxes height driver a b Hsh Ext Inline) as Hle.
  rewrite Rb in Hle.
  destruct (resultLe_done_inv eq _ eff Hle) as [Miss | [e' [Ra ->]]]; auto.
Qed.
