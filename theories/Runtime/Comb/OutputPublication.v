From Stdlib Require Import List.
From Cyclith.Runtime Require Import Comb.ConcreteComb Comb.ExternalComb
  Comb.StablePublication.
From Cyclith.Runtime Require Import Comb.CombSettling Comb.FlatEval Comb.DriverSemantics
  Comb.FlatOrder.
Require Import Cyclith.Runtime.Comb.CombEnumeration.
Require Import Cyclith.IR.IR Cyclith.Check.Core.Aggregate.
From Cyclith.Activation.Exec Require Import HMap Operands Deposit Eval Address Output.
From Cyclith.Activation.Proofs Require Import Operands.
Require Import Cyclith.Activation.Spec.Address.
Import ListNotations.

(** Output transport does not identify the two child nodes: it identifies
    only the successfully read value, using the child environment order. *)
Lemma outputDriver_success_le d h external parent j port binding a b path :
  PublicationSnapshotLe a b ->
  SuccessLe
    (runDriver d h external (Build_LocatedDriver path (OutputDriver parent j port binding)) a)
    (runDriver d h external (Build_LocatedDriver path (OutputDriver parent j port binding)) b).
Proof.
  intros LE xs A. unfold runDriver in A |- *. cbn [driver_path driver_body] in *.
  apply next_done in A as [x [X A]]. apply require_done in X.
  destruct (publication_descend _ _ _ _ LE X) as [y [Y E]].
  rewrite Y. cbn [require next].
  apply next_done in A as [p [P A]]. rewrite P. cbn [next].
  apply next_done in A as [sub [S A]]. apply require_done in S.
  assert (D : descend (path ++ [j]) a = Some sub).
  { rewrite publication_descend_app,X. cbn. now rewrite S. }
  destruct (publication_descend _ _ _ _ LE D) as [other [T F]].
  rewrite publication_descend_app,Y in T. cbn in T.
  destruct (child y j) as [sub'|] eqn:Sub; [|discriminate].
  injection T as <-. cbn [require next].
  apply next_done in A as [value [V A]].
  rewrite (fetch_le _ _ _ F _ V). cbn [next].
  apply next_done in A as [write [W A]].
  rewrite (captureOutput_le _ _ _ _ _ _ _ E _ W). cbn [next].
  destruct write as [[addr val]|]; [|exact A].
  exact (publication_store_then _ _ _ _ _ E _ A).
Qed.

Section TransportHelpers.
Variable continuous_transport : forall d h external owner c a b path,
  PublicationSnapshotLe a b -> SuccessLe
    (runDriver d h external (Build_LocatedDriver path (ContinuousDriver owner c)) a)
    (runDriver d h external (Build_LocatedDriver path (ContinuousDriver owner c)) b).
Variable input_transport : forall d h external parent j port binding a b path,
  PublicationSnapshotLe a b -> SuccessLe
    (runDriver d h external (Build_LocatedDriver path (InputDriver parent j port binding)) a)
    (runDriver d h external (Build_LocatedDriver path (InputDriver parent j port binding)) b).
Variable external_transport : forall d clocks boxes h parent j path a b x y,
  PublicationSnapshotLe a b -> descend path a = Some x -> descend path b = Some y ->
  child x j = child y j -> SuccessLe
    (runDriver d h (externalDriver d clocks boxes) (Build_LocatedDriver path (ExternalDriver parent j)) a)
    (runDriver d h (externalDriver d clocks boxes) (Build_LocatedDriver path (ExternalDriver parent j)) b).
Lemma driver_publication_transport_aux d clocks boxes h dr a b xs result :
  In dr (enumerateDrivers d clocks (selectedExternal boxes)) ->
  Extends boxes a b ->
  runDriver d h (externalDriver d clocks boxes) dr a = Done xs ->
  Completed result -> runDriver d h (externalDriver d clocks boxes) dr b = result ->
  exists ys, result = Done ys /\ forall w, In w xs -> In w ys.
Proof.
  intros D L A C B.
  pose proof (publication_snapshot_extends _ _ _ L) as LE.
  assert (Finish : SuccessLe
    (runDriver d h (externalDriver d clocks boxes) dr a)
    (runDriver d h (externalDriver d clocks boxes) dr b) ->
    exists ys, result = Done ys /\ forall w, In w xs -> In w ys).
  { intro S. exists xs. split; [pose proof (S xs A); congruence|auto]. }
  destruct dr as [path body]. destruct body.
  - apply Finish. now apply continuous_transport.
  - unfold runDriver in A,B. cbn [driver_path driver_body] in A,B.
    apply next_done in A as [x [X A]]. apply require_done in X.
    destruct (publication_descend _ _ _ _ LE X) as [y [Y E]].
    rewrite Y in B. cbn [require next] in B.
    apply next_done in A as [p [P A]]. rewrite P in B. cbn [next] in B.
    exact (publication_process _ _ _ _ _ _ _ _ E A C B).
  - apply Finish. now apply input_transport.
  - apply Finish. now apply outputDriver_success_le.
  - apply Finish.
    unfold runDriver in A. cbn [driver_path driver_body] in A.
    apply next_done in A as [x [X A]]. apply require_done in X.
    destruct (publication_descend _ _ _ _ LE X) as [y [Y E]].
    eapply external_transport; [exact LE|exact X|exact Y|].
    destruct (boxes child) as [box|] eqn:J.
    + eapply (proj2 (proj2 L) path child x y); eauto; [|congruence].
      pose proof (enumerateDrivers_no_opaque_path _ _ _ _ D) as P.
      rewrite Forall_forall in P |- *. intros i I. specialize (P i I).
      unfold selectedExternal in P. destruct (boxes i); congruence.
    + unfold externalDriver,externalCall in A. rewrite J in A.
      cbn [require next] in A. discriminate.
Qed.
End TransportHelpers.

Lemma continuousDriver_success_le d h external owner c a b path :
  PublicationSnapshotLe a b ->
  SuccessLe
    (runDriver d h external (Build_LocatedDriver path (ContinuousDriver owner c)) a)
    (runDriver d h external (Build_LocatedDriver path (ContinuousDriver owner c)) b).
Proof.
  intros LE xs A. unfold runDriver in A |- *. cbn [driver_path driver_body] in *.
  apply next_done in A as [x [X A]]. apply require_done in X.
  destruct (publication_descend _ _ _ _ LE X) as [y [Y E]].
  rewrite Y. cbn [require next].
  exact (success_next _ _ _ _ (publication_continuous _ _ _ _ _ _ E)
    (fun _ => success_refl _) xs A).
Qed.

Lemma inputDriver_success_le d h external parent j port binding a b path :
  PublicationSnapshotLe a b ->
  SuccessLe
    (runDriver d h external (Build_LocatedDriver path (InputDriver parent j port binding)) a)
    (runDriver d h external (Build_LocatedDriver path (InputDriver parent j port binding)) b).
Proof.
  intros LE xs A. unfold runDriver in A |- *. cbn [driver_path driver_body] in *.
  apply next_done in A as [x [X A]]. apply require_done in X.
  destruct (publication_descend _ _ _ _ LE X) as [y [Y E]].
  rewrite Y. cbn [require next].
  apply next_done in A as [p [P A]]. rewrite P. cbn [next].
  apply next_done in A as [l [L A]]. rewrite L. cbn [next].
  assert (R : SuccessLe
    (match binding with
     | InputValue e => runExpr d parent (expressionRunner d parent h) (enter x) e
     | InputDefault e => next (require (child x j)) (fun sub =>
         runExpr d j (expressionRunner d j h) (enter sub) e)
     | _ => Invalid end)
    (match binding with
     | InputValue e => runExpr d parent (expressionRunner d parent h) (enter y) e
     | InputDefault e => next (require (child y j)) (fun sub =>
         runExpr d j (expressionRunner d j h) (enter sub) e)
     | _ => Invalid end)).
  { destruct binding; try apply success_refl; [now apply runExpr_le|].
    intros value V. apply next_done in V as [sub [S V]]. apply require_done in S.
    assert (D : descend (path ++ [j]) a = Some sub).
    { rewrite publication_descend_app,X. cbn. now rewrite S. }
    destruct (publication_descend _ _ _ _ LE D) as [other [T F]].
    rewrite publication_descend_app,Y in T. cbn in T.
    destruct (child y j) as [sub'|] eqn:Sub; [|discriminate].
    injection T as <-. cbn [require next]. exact (runExpr_le _ _ _ _ _ _ F _ V). }
  exact (success_next _ _ _ _ R (fun _ => success_refl _) xs A).
Qed.

Lemma externalDriver_success_le d clocks boxes h parent j path a b x y :
  PublicationSnapshotLe a b ->
  descend path a = Some x -> descend path b = Some y ->
  child x j = child y j ->
  SuccessLe
    (runDriver d h (externalDriver d clocks boxes)
      (Build_LocatedDriver path (ExternalDriver parent j)) a)
    (runDriver d h (externalDriver d clocks boxes)
      (Build_LocatedDriver path (ExternalDriver parent j)) b).
Proof.
  intros LE X Y O. unfold runDriver. cbn [driver_path driver_body].
  rewrite X,Y. cbn [require next]. unfold externalDriver.
  apply success_next; [|intro; apply success_refl].
  eapply publication_external_call; eauto using publication_nodes.
Qed.

Lemma outputDriver_publication d h external parent j port binding a b path xs ys :
  PublicationSnapshotLe a b ->
  runDriver d h external (Build_LocatedDriver path (OutputDriver parent j port binding)) a = Done xs ->
  runDriver d h external (Build_LocatedDriver path (OutputDriver parent j port binding)) b = Done ys ->
  xs = ys.
Proof.
  intros E A B. pose proof (outputDriver_success_le d h external parent j port binding a b path E xs A).
  congruence.
Qed.

Lemma externalCall_output_persists d clocks boxes h parent j path a b x y resultA resultB :
  PublicationSnapshotLe a b ->
  descend path a = Some x -> descend path b = Some y ->
  child x j = child y j ->
  externalCall d clocks boxes h parent j path a = Done resultA ->
  externalCall d clocks boxes h parent j path b = Done resultB ->
  resultA = resultB.
Proof.
  intros E X Y O A B.
  pose proof (publication_external_call d clocks boxes h parent j path a b x y
    (publication_nodes _ _ _ _ _ E X Y) X Y O resultA A). congruence.
Qed.

Theorem driver_publication_transport d clocks boxes h dr a b xs result :
  In dr (enumerateDrivers d clocks (selectedExternal boxes)) -> Extends boxes a b ->
  runDriver d h (externalDriver d clocks boxes) dr a = Done xs ->
  Completed result -> runDriver d h (externalDriver d clocks boxes) dr b = result ->
  exists ys, result = Done ys /\ forall w, In w xs -> In w ys.
Proof.
  apply driver_publication_transport_aux.
  - exact continuousDriver_success_le.
  - exact inputDriver_success_le.
  - exact externalDriver_success_le.
Qed.

(** This is the transport argument of [Publication.barrier_publishes]. *)
Corollary driver_root_publication_transport d clocks boxes dr h a b xs result p l k v :
  In dr (enumerateDrivers d clocks (selectedExternal boxes)) -> Extends boxes a b ->
  runDriver d h (externalDriver d clocks boxes) dr a = Done xs ->
  Completed result -> runDriver d h (externalDriver d clocks boxes) dr b = result ->
  In (scoped p (RootAt l (InstanceSlot k)) v) xs ->
  exists ys, result = Done ys /\ In (scoped p (RootAt l (InstanceSlot k)) v) ys.
Proof.
  intros D L A C B I.
  destruct (driver_publication_transport _ _ _ _ _ _ _ _ _ D L A C B)
    as [ys [R M]]. exists ys. split; [exact R|now apply M].
Qed.
