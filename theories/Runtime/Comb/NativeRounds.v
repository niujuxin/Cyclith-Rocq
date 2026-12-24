From Stdlib Require Import List Arith PeanoNat Lia.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Runtime.Comb.CombSettling
  Cyclith.Runtime.Comb.ConcreteComb Cyclith.Runtime.Comb.ExternalComb
  Cyclith.Runtime.Comb.DriverSemantics.
Require Import Cyclith.Activation.Exec.HMap
  Cyclith.Activation.Exec.Operands.
Require Import Cyclith.Activation.Proofs.Stability
  Cyclith.Activation.Proofs.Eval.
Import ListNotations.

(* A successful round cannot hide a hard driver failure, even when it is
   still pending.  This fact does not require any height-stability premise. *)
Definition RoundCompleted {A} (r : Result A) :=
  r = Missing \/ exists w, r = Done w.

Lemma finishEffects_done_completed {A} merge snapshot
    (rs : list (Result A)) result :
  finishEffects merge snapshot rs = Done result -> Forall RoundCompleted rs.
Proof.
  unfold finishEffects.
  destruct (Nat.max _ _) as [|rank] eqn:E.
  - intro H. assert (Z : hardErrors rs = 0).
    { pose proof (Nat.le_max_l (hardErrors rs)
        (hardRank (merge snapshot (effects rs)))); lia. }
    clear H E. induction rs as [|r rs IH]; cbn [hardErrors] in Z; constructor.
    + destruct r; cbn [hardRank] in Z; unfold RoundCompleted; eauto; lia.
    + apply IH. lia.
  - destruct rank as [|[|rank]]; discriminate.
Qed.

Section NativeRounds.
  Variables (d : TypedDesign) (clocks : list SymbolId)
    (etrs : CombExternals) (initial : Result HMap).
  Let rt := typedDesignRuntime d clocks etrs initial.
  Let drivers := enumerateDrivers d clocks (selectedExternal etrs).
  Let run := fun h dr s => runDriver d h (externalDriver d clocks etrs) dr s.

  Lemma native_observations_common_height s rs :
    Forall2 (fun dr r => exists h, run h dr s = r) drivers rs ->
    Forall RoundCompleted rs ->
    exists h, forall k, (h <= k)%nat -> map (fun dr => run k dr s) drivers = rs.
  Proof.
    intros O. induction O as [|dr r ds rs Obs O IH].
    - exists 0. reflexivity.
    - intros C. inversion C as [|? ? Cr Cs]; subst.
      destruct Obs as [h Obs].
      destruct (IH Cs) as [k K]. exists (h+k). intros n L. cbn.
      f_equal.
      + unfold run. eapply DriverSemantics.driver_stable with (h := h); [lia|exact Cr|exact Obs].
      + apply K. lia.
  Qed.

  Theorem native_round_observations_completed s rs result :
    Observations rt s rs -> finishRound rt s rs = Done result ->
    Forall RoundCompleted rs.
  Proof. intros O H. eapply finishEffects_done_completed; exact H. Qed.

  Theorem native_round_exact s result :
    RoundStep rt s result <-> exists h,
      concreteRound d clocks (selectedExternal etrs)
        (externalDriver d clocks etrs) h s = Done result.
  Proof.
    split.
    - intros [rs [O F]].
      pose proof (native_round_observations_completed s rs result O F) as C.
      change (Forall2 (fun dr r => exists h, run h dr s = r) drivers rs) in O.
      destruct (native_observations_common_height s rs O C) as [h H].
      exists h. unfold concreteRound. change
        (finishConcreteRound s (map (fun dr => run h dr s) drivers) = Done result).
      rewrite (H h ltac:(lia)). exact F.
    - intros [h H]. apply (singleRound_sound rt h s result). exact H.
  Qed.

  Lemma native_successful_round_stable h k s result :
    (h <= k)%nat -> singleRound rt h s = Done result ->
    singleRound rt k s = Done result.
  Proof.
    intros L H.
    assert (C : Forall RoundCompleted (observations rt h s)).
    { eapply finishEffects_done_completed; exact H. }
    assert (E : observations rt k s = observations rt h s).
    { unfold observations in *. change (Forall RoundCompleted
        (map (fun dr => run h dr s) drivers)) in C.
      change (map (fun dr => run k dr s) drivers =
        map (fun dr => run h dr s) drivers).
      clear H. induction drivers as [|dr ds IH]; cbn [map] in C |- *; [reflexivity|].
      inversion C as [|? ? Cr Cs]; subst.
      apply (f_equal2 (@cons _)); [|apply IH; exact Cs].
      unfold run. eapply DriverSemantics.driver_stable with (h := h); [exact L|exact Cr|reflexivity]. }
    unfold singleRound. rewrite E. exact H.
  Qed.

  Theorem native_round_deterministic s a b :
    RoundStep rt s a -> RoundStep rt s b -> a = b.
  Proof.
    rewrite !native_round_exact. intros [h H] [k K].
    pose proof (native_successful_round_stable h (h+k) s a ltac:(lia) H).
    pose proof (native_successful_round_stable k (h+k) s b ltac:(lia) K).
    congruence.
  Qed.

  (* A persistent non-exhausted Unsafe driver excludes every successful
     round.  The quantification is necessary: successful observations alone
     are stable; hard failures are not assumed stable here. *)
  Theorem native_persistent_unsafe_no_step s dr :
    In dr drivers ->
    (forall h, run h dr s <> Exhausted -> run h dr s = Unsafe) ->
    forall result, ~ RoundStep rt s result.
  Proof.
    intros I U result S. apply native_round_exact in S as [h H].
    assert (C : Forall RoundCompleted (map (fun dr => run h dr s) drivers)).
    { eapply finishEffects_done_completed; exact H. }
    assert (In (run h dr s) (map (fun q => run h q s) drivers)) as M.
    { apply in_map_iff. exists dr. split; [reflexivity|exact I]. }
    apply Forall_forall with (x := run h dr s) in C; [|exact M].
    assert (N : run h dr s <> Exhausted).
    { destruct C as [->|[w ->]]; discriminate. }
    specialize (U h N). rewrite U in C.
    destruct C as [E|[w E]]; discriminate.
  Qed.

  (* Nonexternal drivers refine every non-exhausted result, including Unsafe.
     External calls only promise stability of completed observations. *)
  Lemma native_nonexternal_driver_more dr s h k :
    (forall parent child, driver_body dr <> ExternalDriver parent child) ->
    h <= k -> Refines (run h dr s) (run k dr s).
  Proof.
    intros N L. unfold run, runDriver.
    apply refines_next; [apply refines_refl|intro node].
    destruct (driver_body dr) eqn:B.
    - apply refines_next;
        [apply captureContinuous_more; exact L|intro; apply refines_refl].
    - apply refines_next; [apply refines_refl|intro p].
      apply processEffect_more; exact L.
    - do 2 (apply refines_next; [apply refines_refl|intro]).
      apply refines_next.
      + destruct binding; cbn; try apply refines_refl.
        * apply refines_expr. apply expressionRunner_more; exact L.
        * apply refines_next; [apply refines_refl|intro].
          apply refines_expr. apply expressionRunner_more; exact L.
      + intro. apply refines_next; [apply refines_refl|intro; apply refines_refl].
    - do 3 (apply refines_next; [apply refines_refl|intro]).
      apply refines_next; [apply captureOutput_more; exact L|intro; apply refines_refl].
    - exfalso. eapply N; reflexivity.
  Qed.

  Theorem native_unsafe_no_step s dr h :
    In dr drivers ->
    (forall parent child, driver_body dr <> ExternalDriver parent child) ->
    run h dr s = Unsafe -> forall result, ~ RoundStep rt s result.
  Proof.
    intros I N U result S. apply native_round_exact in S as [k K].
    assert (C : Forall RoundCompleted (map (fun dr => run k dr s) drivers)).
    { eapply finishEffects_done_completed; exact K. }
    assert (M : In (run k dr s) (map (fun q => run k q s) drivers)).
    { apply in_map_iff. exists dr. auto. }
    apply Forall_forall with (x := run k dr s) in C; [|exact M].
    pose proof (native_nonexternal_driver_more dr s h (h+k) N ltac:(lia)) as R.
    unfold Refines in R. specialize (R ltac:(rewrite U; discriminate)).
    assert (E : run (h+k) dr s = run k dr s).
    { unfold run. eapply DriverSemantics.driver_stable with (h := k);
        [lia|exact C|reflexivity]. }
    rewrite E, U in R. destruct C as [C|[w C]]; rewrite C in R; discriminate R.
  Qed.
End NativeRounds.

(* Determinism is enough for uniqueness and for stalled-prefix exclusion.
   These arguments concern the native relation, not a bounded interpreter. *)
Section DeterministicSettling.
  Context {Effect : Type} (rt : EffectRuntime.Runtime Effect).
  Context (deterministic : forall s a b,
    RoundStep rt s a -> RoundStep rt s b -> a = b).

  Inductive RoundPath : HMap -> HMap -> Prop :=
  | path_refl : forall s, RoundPath s s
  | path_cons : forall s r t, RoundStep rt s r ->
      RoundPath (round_state r) t -> RoundPath s t.

  Lemma roundPath_trans s t u : RoundPath s t -> RoundPath t u -> RoundPath s u.
  Proof. intros H K. induction H; eauto using RoundPath. Qed.

  Lemma chain_roundPath s t : chain rt s t -> RoundPath s t.
  Proof.
    intro H. induction H.
    - constructor.
    - eapply roundPath_trans; [exact IHchain|].
      econstructor; [exact H0|constructor].
  Qed.

  Lemma stationary_path s r t :
    RoundStep rt s r -> round_state r = s -> RoundPath s t -> t = s.
  Proof.
    intros R E P. induction P.
    - reflexivity.
    - assert (Q : r0 = r) by (eapply deterministic; eauto).
      subst r0. rewrite E in IHP. eapply IHP; [exact R|reflexivity].
  Qed.

  Lemma stationary_path_compare s x y rx ry :
    RoundPath s x -> RoundPath s y ->
    RoundStep rt x rx -> round_state rx = x ->
    RoundStep rt y ry -> round_state ry = y -> x = y.
  Proof.
    intro P. revert y rx ry. induction P as [s|s r t R P IH];
      intros y rx ry Q X EX Y EY.
    - symmetry. eapply stationary_path; eauto.
    - inversion Q as [|s' r' t' R' Q']; subst.
      + eapply stationary_path; [exact Y|reflexivity|].
        econstructor; [exact R|exact P].
      + assert (E : r = r') by (eapply deterministic; eauto).
        subst r'. exact (IH _ rx ry Q' X eq_refl Y eq_refl).
  Qed.

  Theorem deterministic_combSettled_unique x y :
    CombSettled rt x -> CombSettled rt y -> x = y.
  Proof.
    intros [i [I [[C X] O]]] [j [J [[D Y] P]]].
    assert (i = j) by congruence. subst j.
    exact (stationary_path_compare i x y _ _ (chain_roundPath _ _ C)
      (chain_roundPath _ _ D) X eq_refl Y eq_refl).
  Qed.

  Theorem stalled_chain_no_combSettled i s r :
    runtime_initial rt = Done i -> chain rt i s -> RoundStep rt s r ->
    round_state r = s ->
    (round_pending r = true \/ runtime_outputs_bound rt s = false) ->
    forall t, ~ CombSettled rt t.
  Proof.
    intros I C R E B t [j [J [[D F] O]]].
    assert (i = j) by congruence. subst j.
    assert (s = t).
    { exact (stationary_path_compare i s t r _ (chain_roundPath _ _ C)
        (chain_roundPath _ _ D) R E F eq_refl). }
    subst t. unfold CompleteFixedPoint in F.
    assert (Q : r = {| round_state := s; round_pending := false |})
      by (eapply deterministic; eauto).
    destruct B as [B|B]; [rewrite Q in B; discriminate|congruence].
  Qed.
End DeterministicSettling.

Theorem finite_stalled_missing_no_combSettled {Effect}
    (rt : EffectRuntime.Runtime Effect)
    (deterministic : forall s a b,
      RoundStep rt s a -> RoundStep rt s b -> a = b)
    i s r n h :
  runtime_initial rt = Done i -> chain rt i s ->
  singleRound rt h s = Done r -> round_state r = s ->
  (round_pending r = true \/ runtime_outputs_bound rt s = false) ->
  settleFrom rt (S n) h s = Missing /\ forall t, ~ CombSettled rt t.
Proof.
  intros I C R E B. split.
  - cbn [settleFrom settleLoop]. rewrite R. cbn. rewrite E.
    assert (Q : runtime_equal rt s s = true).
    { apply runtime_equal_spec. reflexivity. }
    rewrite Q. destruct B as [B|B]; [now rewrite B|].
    rewrite B. now destruct (round_pending r).
  - eapply stalled_chain_no_combSettled; eauto using singleRound_sound.
Qed.

Corollary native_combSettled_unique
    d clocks etrs initial x y :
  CombSettled (typedDesignRuntime d clocks etrs initial) x ->
  CombSettled (typedDesignRuntime d clocks etrs initial) y -> x = y.
Proof.
  apply deterministic_combSettled_unique.
  apply native_round_deterministic.
Qed.

Corollary native_finite_stalled_missing_no_combSettled
    d clocks etrs initial i s r n h :
  runtime_initial (typedDesignRuntime d clocks etrs initial) = Done i ->
  chain (typedDesignRuntime d clocks etrs initial) i s ->
  singleRound (typedDesignRuntime d clocks etrs initial) h s = Done r ->
  round_state r = s ->
  (round_pending r = true \/
    runtime_outputs_bound (typedDesignRuntime d clocks etrs initial) s = false) ->
  settleFrom (typedDesignRuntime d clocks etrs initial) (S n) h s = Missing /\
    forall t, ~ CombSettled (typedDesignRuntime d clocks etrs initial) t.
Proof.
  apply finite_stalled_missing_no_combSettled.
  apply native_round_deterministic.
Qed.

Theorem no_initial_step_no_combSettled {Effect}
    (rt : EffectRuntime.Runtime Effect) i :
  runtime_initial rt = Done i ->
  (forall r, ~ RoundStep rt i r) -> forall t, ~ CombSettled rt t.
Proof.
  intros I N t [j [J [[C F] O]]].
  assert (i = j) by congruence. subst j.
  assert (E : t = i).
  { clear F O. induction C as [|before r C IH R]; [reflexivity|].
    subst before. exfalso. exact (N r R). }
  subst t. exact (N _ F).
Qed.
