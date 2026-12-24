From Stdlib Require Import List Lia.
From Cyclith.Runtime Require Import Comb.CombSettling Comb.ConcreteComb Comb.ExternalComb
  Comb.NativeRounds Cycle.MTrs.
From Cyclith Require Import IR.IR Activation.Exec.HMap Activation.Exec.Operands.

Section Replay.
Context (d : TypedDesign) (clocks : list SymbolId) (boxes : CombExternals) (init : Result HMap).
Let rt := typedDesignRuntime d clocks boxes init.

(* A native path needs a common height and one extra barrier to check the
   endpoint. Reflexive steps can be skipped, even at a pending barrier. *)
Lemma native_replay a t : RoundPath rt a t -> CompleteFixedPoint rt t ->
  runtime_outputs_bound rt t = true -> exists n h, forall m k,
  n <= m -> h <= k -> settleFrom rt m k a = Done t.
Proof.
  intro P. induction P as [a|a r t R P IH]; intros F O.
  - unfold CompleteFixedPoint in F. apply native_round_exact in F as [h H].
    exists 1,h. intros [|m] k N K; [lia|].
    pose proof (native_successful_round_stable d clocks boxes init h k a
      (Build_Round a false) K H) as S.
    cbn [settleFrom settleLoop]. unfold rt. rewrite S. cbn [next round_state round_pending].
    assert (E : runtime_equal rt a a = true) by (apply runtime_equal_spec; reflexivity).
    unfold rt in E,O. now rewrite E,O.
  - destruct (IH F O) as [n [h Replay]].
    destruct (runtime_equal rt (round_state r) a) eqn:E.
    + apply runtime_equal_spec in E. rewrite E in Replay. now exists n,h.
    + apply native_round_exact in R as [j J]. exists (S n),(j+h).
      intros [|m] k N K; [lia|].
      pose proof (native_successful_round_stable d clocks boxes init j k a r ltac:(lia) J) as S.
      cbn [settleFrom settleLoop]. unfold rt in E |- *. rewrite S. cbn [next].
      rewrite E. apply Replay; lia.
Qed.

Theorem native_settle_exact t : CombSettled rt t <->
  exists n h, forall m k, n <= m -> h <= k -> settle rt m k = Done t.
Proof.
  split.
  - intros [a [I [[C F] O]]].
    destruct (native_replay a t (chain_roundPath _ _ _ C) F O) as [n [h Replay]].
    exists n,h. intros m k M K. unfold settle. rewrite I. exact (Replay _ _ M K).
  - intros [n [h H]]. exact (settle_sound rt n h _ (H n h (le_n _) (le_n _))).
Qed.
End Replay.

Theorem concreteSettle_exact rt i s t :
  CombSettled (typedDesignRuntime (concrete_design rt) (concrete_clocks rt)
    (importedComb (concrete_imports rt)) (concreteInitial rt i s)) t <->
  exists n h, forall m k, n <= m -> h <= k -> concreteSettle rt m k i s = Done t.
Proof. apply native_settle_exact. Qed.
