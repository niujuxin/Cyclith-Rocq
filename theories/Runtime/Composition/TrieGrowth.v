From Stdlib Require Import List FMapPositive PArith.
Require Import Cyclith.Activation.Exec.HMap.
From Cyclith.Activation.Exec Require Import Deposit Value Operands.
From Cyclith.Activation.Proofs Require Import Operands.
From Cyclith.Runtime Require Import Core.Initial Comb.CombFrame Comb.Publication
  Comb.FlatOrder Comb.CombOriginExternal.

Inductive Added : ValueMap -> ValueMap -> Prop :=
| added_refl : forall m, Added m m
| added_add : forall m n k v, Added m n -> Added m (PositiveMap.add k v n).

Lemma Added_trans m n p : Added m n -> Added n p -> Added m p.
Proof. intros A B. induction B; eauto using Added. Qed.

Definition branch (right : bool) (m : ValueMap) : ValueMap :=
  match m with PositiveMap.Leaf _ => m | PositiveMap.Node l _ r => if right then r else l end.
Lemma added_branch m n r : Added m n -> Added (branch r m) (branch r n).
Proof.
  induction 1; [constructor|]. destruct n,k,r; cbn in *; eauto using Added.
Qed.

Lemma added_leaf m p : Added m (PositiveMap.Leaf Value) -> Added m p ->
  (forall k, PositiveMap.find k p = None) -> PositiveMap.Leaf Value = p.
Proof.
  intros A B. inversion A; subst; [|destruct k,n; discriminate].
  inversion B; subst; [reflexivity|]. intro Gone. specialize (Gone k). rewrite PositiveMap.gss in Gone. discriminate.
Qed.

Theorem added_equal m n p : Added m n -> Added m p ->
  (forall k, PositiveMap.find k n = PositiveMap.find k p) -> n = p.
Proof.
  revert m p. induction n as [|l L v r R]; intros m p A B E.
  - eapply added_leaf; [exact A|exact B|]. intro k. rewrite <- E. apply PositiveMap.gempty.
  - destruct p as [|u w t].
    + symmetry. eapply added_leaf; [exact B|exact A|]. intro k. rewrite E. apply PositiveMap.gempty.
    + f_equal.
      * exact (L _ _ (added_branch _ _ false A) (added_branch _ _ false B) (fun k => E (xO k))).
      * exact (E xH).
      * exact (R _ _ (added_branch _ _ true A) (added_branch _ _ true B) (fun k => E (xI k))).
Qed.

Lemma added_bind e k v : Added (own e) (own (bind e k v)).
Proof. destruct k; cbn; constructor; constructor. Qed.

Lemma added_deposit e ps after : deposit e ps = Done after -> Added (own e) (own after).
Proof.
  revert e. induction ps as [|p ps IH]; intros e D; cbn [deposit] in D.
  - injection D as <-. constructor.
  - apply next_done in D as [mid [M D]]. eapply Added_trans; [|exact (IH mid D)].
    unfold depositOne,writeLeaf in M. destruct (readLeaf _ _); cbn [fetch next] in M; try discriminate.
    destruct (_ && _)%bool in M; try discriminate. destruct (lookup _ _) in M;
      cbn [require option_map] in M; try discriminate.
    destruct (replaceLeaf _ _ _) in M; cbn [require option_map] in M; try discriminate.
    injection M as <-. apply added_bind.
Qed.

Lemma added_store e a v after : store e a v = Done after -> Added (own e) (own after).
Proof.
  destruct a; cbn [store]; intro H; apply next_done in H as [x [_ H]].
  - injection H as <-. apply added_bind.
  - exact (added_deposit _ _ _ H).
  - exact (added_deposit _ _ _ H).
Qed.

Lemma chain_growth d clocks boxes init a t :
  chain (typedDesignRuntime d clocks boxes init) a t ->
  TreeFrame (fun _ e f => Added (own e) (own f)) a t.
Proof.
  induction 1 as [|s r C IH Step].
  - intro p. destruct (descend p a); auto using added_refl.
  - destruct (barrier_writes _ _ _ _ _ _ Step) as [ws [W _]].
    assert (T : TreeFrame (fun _ e f => Added (own e) (own f)) s (round_state r)).
    { eapply applyEffect_frame; [intros; constructor|intros; eapply Added_trans; eassumption| |exact W].
      intros w M e out Run. exact (added_store _ _ _ _ Run). }
    intro p. specialize (T p). specialize (IH p).
    destruct (descend p a), (descend p s), (descend p (round_state r));
      try contradiction; eauto using Added_trans.
Qed.

Theorem chain_node_equal d clocks boxes boxes' init init' a a' t t' p x x' y y' :
  chain (typedDesignRuntime d clocks boxes init) a t ->
  chain (typedDesignRuntime d clocks boxes' init') a' t' ->
  descend p a=Some x -> descend p a'=Some x' -> descend p t=Some y -> descend p t'=Some y' ->
  variables x=variables x' -> (forall k, bindingAt t p k=bindingAt t' p k) -> variables y=variables y'.
Proof.
  intros C D A B X Y E V. pose proof (chain_growth _ _ _ _ _ _ C p) as L.
  pose proof (chain_growth _ _ _ _ _ _ D p) as R. rewrite A,X in L. rewrite B,Y in R.
  cbn [enter own] in L,R. rewrite E in L. eapply added_equal; [exact L|exact R|].
  intro k. specialize (V (symbolOfKey k)). unfold bindingAt in V. rewrite X,Y in V.
  rewrite <- (symbolOfKey_inverse k). exact V.
Qed.
