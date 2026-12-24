From Stdlib Require Import List.
Require Import Cyclith.Runtime.Cycle.MTrs.
Require Import Cyclith.Check.Clock.
Import ListNotations.

(* Reuse the static checker's clock diagnostics, but also check the actual domain
   consumed by the runtime. StaticValid alone does not fix unused clocks. *)
Definition clockOK v := match v with Ok => true | Err _ => false end.

Definition checkCycleClocksAt d root edge clocks :=
  memberb symbol_id_eq_dec root (topPins d) &&
  (if list_eq_dec symbol_id_eq_dec clocks (clockSet d edge root) then true else false) &&
  closedb d edge clocks &&
  clockOK (inspect (verifyPin d edge root) (demands d)) &&
  clockOK (noUse "InternalDriver"%string clocks (clockWrites d)) &&
  clockOK (noUse "ClockAsData"%string clocks (dataUses d clocks)).

Lemma clockOK_sound v : clockOK v = true -> v = Ok.
Proof. destruct v; congruence || discriminate. Qed.

Lemma checkCycleClocksAt_sound d root edge clocks :
  checkCycleClocksAt d root edge clocks = true ->
  ClockDomain d edge root clocks /\
  (forall u, In u (demands d) ->
    Clock.polarity u = edge /\ Routed d edge root clocks (pin u)) /\
  Absent clocks (clockWrites d) /\ Absent clocks (dataUses d clocks).
Proof.
  unfold checkCycleClocksAt. rewrite !andb_true_iff.
  intros [[[[[R Eq] C] Pins] W] U]. apply member_sound in R.
  destruct (list_eq_dec _ _ _) as [->|]; [|discriminate].
  pose proof (clockSet_domain d edge root R C) as Domain.
  split; [split; [exact R|split; [exact Domain|now apply closedb_sound]]|].
  split.
  - intros u M. pose proof (inspect_sound _ _ (clockOK_sound _ Pins) u M) as P.
    unfold verifyPin in P. destruct (edge_dec _ _) as [E|]; [|discriminate].
    destruct (trace d edge (pin u)) as [[r path]|] eqn:T; [|discriminate].
    destruct (symbol_id_eq_dec r root); [subst r|discriminate]. split; [exact E|].
    apply pure_routed; [intros x X; now apply Domain|].
    eapply routed_pure. eapply tracePin_sound; [exact T|]. intros x X. exact X.
  - split; eapply noUse_sound; apply clockOK_sound; eassumption.
Qed.

Definition checkCycleClocks d (clocks : list SymbolId) :=
  match demands d with
  | [] => match clocks with
    | [] => true
    (* Forwarded pins are prepended by clockClosure. The head need not be a root. *)
    | _ :: _ => existsb (fun root => checkCycleClocksAt d root Rising clocks ||
        checkCycleClocksAt d root Falling clocks) (topPins d)
    end
  | first :: _ => match trace d (polarity first) (pin first) with
    | Some (root, _) => checkCycleClocksAt d root (polarity first) clocks
    | None => false end
  end.

Theorem checkCycleClocks_sound d clocks :
  checkCycleClocks d clocks = true -> CycleClocks d clocks.
Proof.
  unfold checkCycleClocks. destruct (demands d) as [|first rest] eqn:D.
  - destruct clocks as [|x tail].
    + intro. left; auto.
    + intro H. apply existsb_exists in H as [r [_ H]]. right.
      apply orb_true_iff in H as [H|H].
      * exists r, Rising. now apply checkCycleClocksAt_sound.
      * exists r, Falling. now apply checkCycleClocksAt_sound.
  - destruct (trace d (polarity first) (pin first)) as [[root path]|]; [|discriminate].
    intro H. right. exists root, (polarity first). now apply checkCycleClocksAt_sound.
Qed.
