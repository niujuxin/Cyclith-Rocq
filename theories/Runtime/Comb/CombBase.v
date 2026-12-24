From Stdlib Require Import List FMapPositive.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Exec.Deposit.
Require Import Cyclith.Activation.Exec.Address.
Require Import Cyclith.Activation.Spec.Address.
Require Import Cyclith.Activation.Spec.Storage.
Require Import Cyclith.Activation.Proofs.InstanceState.
Require Import Cyclith.Activation.Proofs.StorageLaws.
Require Import Cyclith.Activation.Proofs.Operands.
Require Export Cyclith.Runtime.Core.Initial.
Require Import Cyclith.Runtime.Comb.ConcreteComb.
Require Import Cyclith.Activation.Proofs.Deposit.
Import ListNotations.

Definition boundAt (t : HMap) (path : list InstanceId) (s : SymbolId) :=
  match descend path t with
  | Some m => lookup (enter m) (InstanceSlot s)
  | None => None
  end.

Definition BindingsExtend (a b : HMap) :=
  forall path s v, boundAt a path s = Some v -> boundAt b path s = Some v.

Lemma boundAt_save_child m env j path s :
  boundAt (save m env) (j :: path) s = boundAt m (j :: path) s.
Proof. unfold boundAt. cbn [descend]. now rewrite child_save. Qed.

Lemma boundAt_install_same m j t path s :
  boundAt (install m j t) (j :: path) s = boundAt t path s.
Proof. unfold boundAt. cbn [descend]. now rewrite child_install. Qed.

Lemma boundAt_install_other m j k t path s : j <> k ->
  boundAt (install m j t) (k :: path) s = boundAt m (k :: path) s.
Proof. intro D. unfold boundAt. cbn [descend]. now rewrite sibling. Qed.

(* Only the node at the write path needs a value-preservation argument.
   In particular, subtrees owned by opaque imports are not interpreted. *)
Lemma updateAt_bound init path f tree after :
  (forall node out, descend path tree = Some node -> f node = Done out ->
    (forall j, child out j = child node j) /\
    (forall s v, boundAt init path s = Some v ->
      lookup (enter node) (InstanceSlot s) = Some v ->
      lookup (enter out) (InstanceSlot s) = Some v)) ->
  updateAt path f tree = Done after ->
  forall q s v, boundAt init q s = Some v ->
    boundAt tree q s = Some v -> boundAt after q s = Some v.
Proof.
  revert init tree after. induction path as [|j path IH]; intros init tree after F E q s v A B.
  - cbn [updateAt] in E. destruct (F tree after eq_refl E) as [C V].
    destruct q as [|k q].
    + exact (V s v A B).
    + unfold boundAt in *. cbn [descend] in *. now rewrite C.
  - cbn [updateAt] in E. apply next_done in E as [sub [C E]].
    apply require_done in C. apply next_done in E as [out [U E]].
    inversion E; subst after. destruct q as [|k q].
    + unfold boundAt in *. cbn [descend] in *. now rewrite enter_install.
    + destruct (instance_id_eq_dec j k) as [<-|D].
      * rewrite boundAt_install_same. unfold boundAt in A, B.
        cbn [descend] in A, B. rewrite C in B.
        destruct (child init j) as [ini|] eqn:I; [|discriminate].
        eapply (IH ini sub out); [|exact U|exact A|exact B].
        intros node result Reach R.
        assert (Reach' : descend (j :: path) tree = Some node).
        { cbn [descend]. now rewrite C. }
        destruct (F node result Reach' R) as [Children Values].
        split; [exact Children|]. intros x y H. apply Values.
        unfold boundAt. cbn [descend]. now rewrite I.
      * rewrite boundAt_install_other by exact D. exact B.
Qed.

Lemma last_step {A} (path : list A) j i : last path j = last (j :: path) i.
Proof. revert j i. induction path as [|a path IH]; intros j i; [reflexivity|].
  cbn [last]. destruct path; [reflexivity|apply IH]. Qed.

Lemma flops_open_keys d etrs i init path node :
  FlopsKeys d etrs i init -> Forall (fun j => etrs j = None) (i :: path) ->
  descend path init = Some node ->
  KeysWithin (FlopsKey d (last path i)) node.
Proof.
  revert i init node. induction path as [|j path IH]; intros i init node K O D.
  - cbn [descend] in D. inversion D; subst node.
    inversion O; subst. inversion K; subst; congruence || assumption.
  - inversion O as [|? ? Open Tail]; subst.
    inversion K as [valid Closed State|Open' Local Children]; subst; [congruence|].
    cbn [descend] in D. destruct (child init j) as [sub|] eqn:C; [|discriminate].
    specialize (IH j sub node (proj2 (Children j sub C)) Tail D).
    now rewrite <- last_step.
Qed.

Lemma cycle_open_keys d clocks etrs inputs init path node :
  CycleStateFit d clocks etrs inputs init ->
  Forall (fun j => etrs j = None) (rootInstance d :: path) ->
  descend path init = Some node ->
  KeysWithin (fun s => InputKey d clocks (last path (rootInstance d)) s \/
    FlopsKey d (last path (rootInstance d)) s) node.
Proof.
  intros [IF [assembled [[TF FK] ->]]] Open D.
  destruct path as [|j path].
  - cbn [descend] in D. inversion D; subst node.
    intros k v V.
    assert (Vars : variables (save assembled (Build_Env
      (overlayValues (variables assembled) (variables inputs)) (PositiveMap.empty Value))) =
      overlayValues (variables assembled) (variables inputs)) by (destruct assembled; reflexivity).
    rewrite Vars in V. change (PositiveMap.find k
      (overlayValues (variables assembled) (variables inputs)) = Some v) in V.
    rewrite overlayValues_find in V.
    destruct (PositiveMap.find k (variables inputs)) as [x|] eqn:I.
    + destruct (proj1 (proj2 IF) k x I) as [s [K S]]. exists s. auto.
    + pose proof (flops_open_keys d etrs (rootInstance d) assembled [] assembled
        FK Open eq_refl) as K.
      destruct (K k v V) as [s [E S]]. exists s. auto.
  - cbn [descend] in D. rewrite child_save in D.
    pose proof (flops_open_keys d etrs (rootInstance d) assembled (j :: path) node
      FK Open D) as K.
    intros k v V. destruct (K k v V) as [s [E S]]. exists s. auto.
Qed.

Lemma tree_open_env d etrs i tree path node :
  TreeFitsEtrs d etrs i tree -> Forall (fun j => etrs j = None) (i :: path) ->
  descend path tree = Some node -> EnvFits d (last path i) (enter node).
Proof.
  revert i tree node. induction path as [|j path IH]; intros i tree node Fit Open D;
    inversion Open as [|? ? O Tail]; subst;
    inversion Fit as [valid Closed State|O' e Entry Env Children Sub]; subst; try congruence.
  - cbn [descend] in D. now inversion D; subst.
  - cbn [descend] in D. destruct (child tree j) as [t|] eqn:C; [|discriminate].
    specialize (IH j t node (Sub j t C) Tail D).
    now rewrite <- last_step.
Qed.

Definition WriteSafe d clocks (etrs : EtrsState) (w : ScopedWrite) : Prop :=
  Forall (fun j => etrs j = None) (rootInstance d :: write_path w) /\
  (forall env out s v,
    EnvFits d (last (write_path w) (rootInstance d)) env ->
    (InputKey d clocks (last (write_path w) (rootInstance d)) s \/
     FlopsKey d (last (write_path w) (rootInstance d)) s) ->
    lookup env (InstanceSlot s) = Some v ->
    store env (write_address w) (write_value w) = Done out ->
    lookup out (InstanceSlot s) = Some v).

(* Root stores need a declared slot layout; partial stores use the existing
   activation deposit theorem rather than re-proving its typing argument. *)
Lemma comb_store_fits d owner env address value out :
  EnvFits d owner env ->
  (forall l k, address = RootAt l k -> SlotLayout d owner k l) ->
  store env address value = Done out -> EnvFits d owner out.
Proof.
  intros Fit Root. destruct address as [l k|l base selector|l parts];
    cbn [store]; intro Run; apply next_done in Run as [x [X E]].
  - inversion E; subst out. apply checked_done in X as [Eq Value].
    eapply bind_fits; [exact Fit|apply Root; reflexivity|exact Value].
  - eapply deposit_fits; eauto.
  - eapply deposit_fits; eauto.
Qed.

(* A successful update supplies its own selected path; openness alone is
   sufficient, with no separate Selected premise. *)
Lemma updateAt_descend path f tree after :
  updateAt path f tree = Done after ->
  exists node out, descend path tree = Some node /\ f node = Done out.
Proof.
  revert tree after. induction path as [|j path IH]; intros tree after E.
  - exists tree, after. auto.
  - cbn [updateAt] in E. apply next_done in E as [sub [C E]].
    apply require_done in C. apply next_done in E as [out [U E]].
    destruct (IH sub out U) as [node [result [D F]]].
    exists node, result. split; [cbn [descend]; now rewrite C|exact F].
Qed.

Theorem applyWrite_preserves_initial d clocks etrs inputs init tree w after :
  CycleStateFit d clocks etrs inputs init ->
  TreeFitsEtrs d etrs (rootInstance d) tree -> WriteSafe d clocks etrs w ->
  applyWrite tree w = Done after ->
  forall path s v, boundAt init path s = Some v ->
    boundAt tree path s = Some v -> boundAt after path s = Some v.
Proof.
  intros Cycle Fit [Open Safe] Run.
  unfold applyWrite in Run.
  eapply updateAt_bound; [|exact Run].
  intros n result Reach R. apply next_done in R as [env [Store E]].
    inversion E; subst result. split; [intro j; apply child_save|].
  intros s v A B. rewrite enter_save.
  change (lookup env (InstanceSlot s) = Some v).
  unfold boundAt in A. destruct (descend (write_path w) init) as [ini|] eqn:I;
    [|discriminate].
  pose proof (cycle_open_keys _ _ _ _ _ _ _ Cycle Open I) as Keys.
  destruct (Keys (symbolKey s) v A) as [x [K Allowed]].
  assert (x = s) by (apply symbolKey_inj; symmetry; exact K). subst x.
  eapply Safe; [eapply tree_open_env; eauto|exact Allowed|exact B|exact Store].
Qed.

Theorem applyEffect_preserves_initial d clocks etrs inputs init tree ws after :
  CycleStateFit d clocks etrs inputs init ->
  TreeFitsEtrs d etrs (rootInstance d) tree ->
  Forall (WriteSafe d clocks etrs) ws ->
  (forall w before result, In w ws ->
    TreeFitsEtrs d etrs (rootInstance d) before ->
    applyWrite before w = Done result ->
    TreeFitsEtrs d etrs (rootInstance d) result) ->
  applyEffect tree ws = Done after ->
  forall path s v, boundAt init path s = Some v ->
    boundAt tree path s = Some v -> boundAt after path s = Some v.
Proof.
  intros Cycle. revert tree after. induction ws as [|w ws IH];
    intros tree after Fit Safe Preserve Run path s v A B.
  - cbn [applyEffect] in Run. now inversion Run; subst.
  - inversion Safe as [|? ? W Rest]; subst.
    cbn [applyEffect] in Run. apply next_done in Run as [mid [Step Run]].
    eapply IH; [eapply Preserve; [now left|exact Fit|exact Step]|exact Rest| |exact Run|exact A|].
    + intros x before result InX. apply Preserve. now right.
    + eapply applyWrite_preserves_initial; eauto.
Qed.

Corollary applyEffect_extends_initial d clocks etrs inputs init tree ws after :
  CycleStateFit d clocks etrs inputs init ->
  TreeFitsEtrs d etrs (rootInstance d) tree -> BindingsExtend init tree ->
  Forall (WriteSafe d clocks etrs) ws ->
  (forall w before result, In w ws ->
    TreeFitsEtrs d etrs (rootInstance d) before ->
    applyWrite before w = Done result ->
    TreeFitsEtrs d etrs (rootInstance d) result) ->
  applyEffect tree ws = Done after -> BindingsExtend init after.
Proof.
  intros C F Ext S P R path s v A.
  eapply applyEffect_preserves_initial; eauto.
Qed.
