From Stdlib Require Import List Bool Arith Lia Sorting.Permutation.
Require Import Cyclith.Runtime.Comb.CombSettling.
Require Import Cyclith.Activation.Exec.Operands.
Import ListNotations.

(** Storage-independent masked Jacobi control. Every activation observes the
    same snapshot; only successful, complete activation logs are collected. *)
Section Masked.
Context {Snapshot Effect : Type}.
Context (merge : Snapshot -> list Effect -> Result Snapshot).
Context (equal : Snapshot -> Snapshot -> bool).
Context (outputs : Snapshot -> bool).

Definition finishRound snapshot (rs : list (Result Effect))
    : Result (Snapshot * bool) :=
  let merged := merge snapshot (effects rs) in
  match Nat.max (hardErrors rs) (hardRank merged) with
  | 0 => take after <- merged; Done (after,pending rs)
  | rank => raiseHard rank
  end.

Lemma finishRound_permutation
    (merge_perm : forall s xs ys, Permutation xs ys -> merge s xs = merge s ys)
    snapshot xs ys : Permutation xs ys ->
  finishRound snapshot xs = finishRound snapshot ys.
Proof.
  intro P. unfold finishRound.
  rewrite (merge_perm _ _ _ (effects_permutation _ _ P)),
    (hardErrors_permutation _ _ _ P), (pending_permutation _ _ P).
  reflexivity.
Qed.

Context (step : Snapshot -> Result (Snapshot * bool)).
Fixpoint settleLoop n snapshot : Result Snapshot :=
  match n with
  | 0 => Exhausted
  | S rest => take r <- step snapshot;
      if equal (fst r) snapshot then
        if snd r then Missing
        else if outputs snapshot then Done snapshot else Missing
      else settleLoop rest (fst r)
  end.

Inductive Reachable (initial : Snapshot) : Snapshot -> Prop :=
| initial : Reachable initial initial
| advance : forall before after pending,
    Reachable initial before -> step before = Done (after,pending) ->
    Reachable initial after.

Lemma reachable_trans x y z :
  Reachable x y -> Reachable y z -> Reachable x z.
Proof.
  intros X Y. induction Y; [exact X|eapply advance; eauto].
Qed.

Theorem settleLoop_sound
    (equal_spec : forall a b, equal a b = true -> a = b)
    n initial settled : settleLoop n initial = Done settled ->
    Reachable initial settled /\ step settled = Done (settled,false) /\
    outputs settled = true.
Proof.
  revert initial settled. induction n as [|n IH]; intros initial settled H;
    cbn [settleLoop] in H; [discriminate|].
  destruct (step initial) as [[after pending]| | | |] eqn:S;
    cbn in H; try discriminate.
  destruct (equal after initial) eqn:E.
  - apply equal_spec in E. subst after.
    destruct pending; [discriminate|]. destruct (outputs initial) eqn:O;
      [|discriminate]. inversion H; subst. repeat split; auto. constructor.
  - apply IH in H as [R [F O]]. repeat split; auto.
    eapply reachable_trans; [|exact R].
    eapply advance; [constructor|exact S].
Qed.

Context (refines : Snapshot -> Snapshot -> Prop).
Context (refines_refl : forall s, refines s s).
Context (refines_trans : forall a b c, refines a b -> refines b c -> refines a c).
Context (step_inflationary : forall a b p, step a = Done (b,p) -> refines a b).

Theorem reachable_monotone a b : Reachable a b -> refines a b.
Proof.
  intro R. induction R; [apply refines_refl|].
  eapply refines_trans; [exact IHR|eapply step_inflationary; eauto].
Qed.

End Masked.

(** Rank bounds do not rule out activation exhaustion or hard errors. The
    useful unconditional fact is a bound on successful strict-growth chains. *)
Section Growth.
Context {State : Type} (rank : State -> nat) (bound : nat).
Context (bounded : forall s, rank s <= bound).
Inductive GrowthChain : nat -> State -> State -> Prop :=
| growth_zero : forall s, GrowthChain 0 s s
| growth_next : forall n a b c, GrowthChain n a b ->
    rank b < rank c -> GrowthChain (S n) a c.
Lemma growth_rank n a b : GrowthChain n a b -> rank a + n <= rank b.
Proof. intro H; induction H; lia. Qed.
Theorem growth_bound n a b : GrowthChain n a b -> n <= bound - rank a.
Proof. intro H. pose proof (growth_rank _ _ _ H). pose proof (bounded b). lia. Qed.
End Growth.
