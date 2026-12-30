From Stdlib Require Import List FMapPositive.
From Cyclith.Runtime Require Import Core.InitialBase Comb.CombSettling Comb.ConcreteCombBase
  Comb.ExternalComb.
Require Import Cyclith.IR.IR.
From Cyclith.Activation.Proofs Require Import StorageLaws.
Import ListNotations.

(* The carrier fixes the skeleton and the opaque subtrees. Only inline
   bindings are ordered by information. No canonical-map assumption is made. *)
Definition bindingAt tree path s :=
  match descend path tree with
  | Some node => lookup (enter node) (InstanceSlot s)
  | None => None end.
Definition FlatLe a b := forall path s v,
  bindingAt a path s = Some v -> bindingAt b path s = Some v.
Definition SameSkeleton a b := forall path,
  descend path a = None <-> descend path b = None.
Definition OpaqueEqual (boxes : CombExternals) a b := forall path j x y,
  Forall (fun i => boxes i = None) path -> boxes j <> None ->
  descend path a = Some x -> descend path b = Some y -> child x j = child y j.
Definition Extends boxes a b :=
  FlatLe a b /\ SameSkeleton a b /\ OpaqueEqual boxes a b.

Lemma extends_refl boxes a : Extends boxes a a.
Proof. repeat split; unfold FlatLe,OpaqueEqual; intros; congruence. Qed.

Lemma extends_trans boxes a b c :
  Extends boxes a b -> Extends boxes b c -> Extends boxes a c.
Proof.
  intros [L [S B]] [M [T C]]. split; [intros p s v E; auto|].
  split; [intro p; specialize (S p); specialize (T p); tauto|].
  intros p j x y P J X Y. destruct (descend p b) as [z|] eqn:Z.
  - rewrite (B p j x z P J X Z). exact (C p j z y P J Z Y).
  - apply (proj2 (S p)) in Z. congruence.
Qed.

Lemma extends_env boxes a b : Extends boxes a b -> forall path,
  match descend path a, descend path b with
  | Some x, Some y => forall k v, lookup (enter x) k = Some v -> lookup (enter y) k = Some v
  | None, None => True | _,_ => False end.
Proof.
  intros [L [S _]] p. specialize (S p). unfold FlatLe,bindingAt in L.
  specialize (L p). destruct (descend p a), (descend p b); try tauto; try intuition discriminate.
  intros [s|s] v; [apply L|]. unfold lookup,enter. cbn [locals]. now rewrite PositiveMap.gempty.
Qed.

Lemma extends_equiv boxes a b : Extends boxes a b -> Extends boxes b a -> TreeEquiv a b.
Proof.
  intros L M p. pose proof (extends_env _ _ _ L p) as A.
  pose proof (extends_env _ _ _ M p) as B.
  destruct (descend p a), (descend p b); try tauto.
  intro k. specialize (A k). specialize (B k).
  destruct (lookup (enter h) k), (lookup (enter h0) k); [symmetry; apply A|symmetry; apply A|apply B|]; reflexivity.
Qed.

(* A completed round is an atomic publication barrier. The obligations below
   are proved for the concrete merge, never supplied by a certificate user. *)
Section Iteration.
Context (rt : EffectRuntime.Runtime CombEffect) (boxes : CombExternals)
        (initial : HMap) (Fits : HMap -> Prop)
        (PublishesAt : HMap -> list InstanceId -> SymbolId -> Value -> Prop).
Let step a b := exists r, RoundStep rt a r /\ round_state r = b.
Context (bottom_fits : Fits initial).
Context (round_frame : forall a b, Fits a -> Extends boxes initial a -> step a b ->
  Fits b /\ Extends boxes initial b /\ SameSkeleton a b /\ OpaqueEqual boxes a b).
Context (born : forall a b p s v, Fits a -> step a b -> bindingAt a p s = None ->
  bindingAt b p s = Some v -> PublishesAt a p s v).
Context (publish : forall a b c p s v, Extends boxes a b ->
  PublishesAt a p s v -> step b c -> bindingAt c p s = Some v).

(* Every binding is either part of the original frame, or has a successful
   producer at some earlier prefix. That producer survives every extension. *)
Definition Supported a := forall p s v, bindingAt a p s = Some v ->
  bindingAt initial p s = Some v \/
  exists origin, Extends boxes origin a /\ PublishesAt origin p s v.
Definition Growing a := Fits a /\ Extends boxes initial a /\ Supported a.

Lemma bottom_growing : Growing initial.
Proof. split; [assumption|]. split; [apply extends_refl|]. intros p s v V. auto. Qed.

Lemma growing_step a b : Growing a -> step a b -> Extends boxes a b /\ Growing b.
Proof.
  intros [F [A H]] S. destruct (round_frame a b F A S) as [G [B [Shape O]]].
  assert (L : Extends boxes a b).
  { split; [|auto]. intros p s v V. destruct (H p s v V) as [I|[z [Z P]]].
    - exact (proj1 B p s v I).
    - exact (publish z a b p s v Z P S). }
  split; [assumption|]. split; [assumption|]. split; [assumption|].
  intros p s v V. destruct (bindingAt a p s) as [u|] eqn:U.
  - assert (E := proj1 L p s u U). assert (u=v) by congruence. subst u.
    destruct (H p s v U) as [I|[z [Z P]]]; [auto|].
    right. exists z. split; [eapply extends_trans; eauto|exact P].
  - right. exists a. split; [assumption|]. eapply born; eauto.
Qed.

Theorem chain_growing a : chain rt initial a -> Growing a.
Proof.
  induction 1 as [|a r C IH R]; [apply bottom_growing|].
  exact (proj2 (growing_step a _ IH (ex_intro _ r (conj R eq_refl)))).
Qed.

Theorem chain_increasing a r : chain rt initial a -> RoundStep rt a r ->
  Extends boxes a (round_state r).
Proof.
  intros C R. apply (proj1 (growing_step a _ (chain_growing a C) (ex_intro _ r (conj R eq_refl)))).
Qed.

(* Comparison is against EVERY complete fixed point above the initial frame,
   including those that are not reachable and may assign dead variables. *)
Theorem chain_least a fixed : chain rt initial a -> Extends boxes initial fixed ->
  CompleteFixedPoint rt fixed -> Extends boxes a fixed.
Proof.
  intros C B FP. induction C as [|a r C IH R]; [exact B|].
  destruct (chain_increasing a r C R) as [L [S O]].
  destruct (chain_growing a C) as [F _].
  split.
  - intros p s v V. destruct (bindingAt a p s) as [u|] eqn:U.
    + assert (E := L p s u U). assert (u=v) by congruence. subst u. exact (proj1 IH p s v U).
    + eapply (publish a fixed fixed p s v IH).
      * eapply born; [exact F|now exists r|exact U|exact V].
      * exists (Build_Round fixed false). auto.
  - destruct IH as [_ [T Q]]. split; [intro p; specialize (S p); specialize (T p); tauto|].
    intros p j x y P J X Y. destruct (descend p a) as [z|] eqn:Z.
    + rewrite <- (O p j z x P J Z X). exact (Q p j z y P J Z Y).
    + apply (proj1 (S p)) in Z. congruence.
Qed.
End Iteration.

Lemma descend_child p a j : descend (p ++ [j]) a =
  match descend p a with Some x => child x j | None => None end.
Proof.
  revert a. induction p as [|i p IH]; intros a; cbn [descend app].
  - destruct (child a j); reflexivity.
  - destruct (child a i); [apply IH|reflexivity].
Qed.

Lemma publication_descend_app p q a :
  descend (p ++ q) a =
    match descend p a with Some x => descend q x | None => None end.
Proof.
  revert a. induction p as [|i p IH]; intro a; cbn; auto.
  destruct (child a i); cbn; auto.
Qed.
