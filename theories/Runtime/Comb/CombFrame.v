From Stdlib Require Import List.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Activation.Exec.Deposit.
Require Import Cyclith.Activation.Exec.Operands.
Require Import Cyclith.Runtime.Comb.ConcreteComb.
Require Import Cyclith.Runtime.Core.State.
Require Import Cyclith.Runtime.Trace.StoreView.
Require Import Cyclith.Activation.Spec.Address.
Require Import Cyclith.Activation.Spec.Deposit.
Require Import Cyclith.Activation.Proofs.StorageLaws.
Require Import Cyclith.Activation.Proofs.Deposit.
Require Import Cyclith.Activation.Proofs.Operands.
Import ListNotations.

Definition Publishes (ws : CombEffect) path s v :=
  exists l, In (scoped path (RootAt l (InstanceSlot s)) v) ws.

Fixpoint OpenPath (etrs : EtrsState) i path : Prop :=
  etrs i = None /\ match path with
  | [] => True
  | j :: rest => OpenPath etrs j rest
  end.

Definition WriteSafe d etrs i w :=
  OpenPath etrs i (write_path w) /\
  match write_address w with
  | RootAt l (InstanceSlot s) =>
      SlotLayout d (last (write_path w) i) (InstanceSlot s) l
  | _ => True
  end.

Lemma enter_fresh m : freshFrame (enter m) = enter m.
Proof. destruct m; reflexivity. Qed.

Lemma last_cons_default {A} (xs : list A) x y : last (x :: xs) y = last xs x.
Proof. revert x y. induction xs; intros; cbn; auto. destruct xs; cbn in *; auto. Qed.

Lemma save_tree_fits d etrs i m e :
  etrs i = None -> TreeFitsEtrs d etrs i m ->
  EnvFits d i (freshFrame e) -> TreeFitsEtrs d etrs i (save m e).
Proof.
  intros O F E. inversion F; subst; [congruence|].
  eapply FitsInline; eauto.
  - now rewrite enter_save.
  - intro j. now rewrite child_save.
  - intros j t C. rewrite child_save in C. eauto.
Qed.

Lemma lookup_fresh e s : lookup (freshFrame e) (InstanceSlot s) = lookup e (InstanceSlot s).
Proof. reflexivity. Qed.

Lemma store_presence_origin e a v out s : store e a v = Done out ->
  (Present e s -> Present (freshFrame out) s) /\
  (Present (freshFrame out) s -> Present e s \/ exists l, a = RootAt l (InstanceSlot s)).
Proof.
  intro H. change ((Present e s -> Present out s) /\
    (Present out s -> Present e s \/ exists l, a = RootAt l (InstanceSlot s))).
  destruct a as [l k|l b u|l aa].
  - cbn [store] in H. apply next_done in H. destruct H as [x [_ H]]. injection H as <-.
    destruct k as [t|t].
    + destruct (symbol_id_eq_dec t s) as [->|N].
      * split; [intros _; exists x; apply lookup_bind|intros _; right; eauto].
      * unfold Present. rewrite lookup_other by congruence. auto.
    + unfold Present. rewrite lookup_other by discriminate. auto.
  - pose proof (store_partial_presence e (Within l b u) v out s ltac:(discriminate) H). tauto.
  - pose proof (store_partial_presence e (Joined l aa) v out s ltac:(discriminate) H). tauto.
Qed.

Definition PresenceFrame ws s path e f :=
  (Present e s -> Present f s) /\
  (Present f s -> Present e s \/ exists v, Publishes ws path s v).

Lemma install_tree_fits d etrs i m j old t :
  etrs i = None -> TreeFitsEtrs d etrs i m ->
  child m j = Some old -> TreeFitsEtrs d etrs j t ->
  TreeFitsEtrs d etrs i (install m j t).
Proof.
  intros O F C T. inversion F; subst; [congruence|].
  eapply FitsInline; eauto.
  - now rewrite enter_install.
  - intro k. destruct (instance_id_eq_dec j k) as [<-|N].
    + rewrite child_install. split; [eauto|]. intros _. eapply H2. eauto.
    + rewrite sibling by exact N. auto.
  - intros k u K. destruct (instance_id_eq_dec j k) as [<-|N].
    + rewrite child_install in K. injection K as <-. exact T.
    + rewrite sibling in K by exact N. eauto.
Qed.

Lemma applyWrite_tree_fits d etrs i tree w after :
  WriteSafe d etrs i w -> TreeFitsEtrs d etrs i tree ->
  applyWrite tree w = Done after -> TreeFitsEtrs d etrs i after.
Proof.
  destruct w as [path a v]. unfold WriteSafe, applyWrite; cbn.
  revert i tree after. induction path as [|j path IH]; intros i tree after [O T] F H;
    cbn [updateAt] in H; destruct O as [O Rest].
  - apply next_done in H. destruct H as [e [S H]]. injection H as <-.
    eapply save_tree_fits; eauto. eapply store_fresh_fits; eauto.
    + rewrite enter_fresh. inversion F; subst; [congruence|assumption].
  - apply next_done in H. destruct H as [sub [C H]].
    apply require_done in C. apply next_done in H. destruct H as [mid [W H]].
    injection H as <-. eapply install_tree_fits; eauto.
    eapply IH; [split; [exact Rest|]| |exact W].
    + rewrite last_cons_default in T. exact T.
    + inversion F; subst; [congruence|eauto].
Qed.

Theorem applyEffect_tree_fits d etrs i tree ws after :
  Forall (WriteSafe d etrs i) ws -> TreeFitsEtrs d etrs i tree ->
  applyEffect tree ws = Done after -> TreeFitsEtrs d etrs i after.
Proof.
  revert tree. induction ws as [|w ws IH]; intros tree Safe F H; cbn [applyEffect] in H.
  - now injection H as <-.
  - inversion Safe; subst. apply next_done in H. destruct H as [mid [W E]].
    eapply IH; [eassumption| |exact E].
    eapply applyWrite_tree_fits; eassumption.
Qed.

(* The relation includes both directions of skeleton preservation. *)
Definition TreeFrame (P : list InstanceId -> Env -> Env -> Prop) tree after :=
  forall path, match descend path tree, descend path after with
  | Some a, Some b => P path (enter a) (enter b)
  | None, None => True
  | _, _ => False
  end.

Lemma descend_save path tree e : path <> [] ->
  descend path (save tree e) = descend path tree.
Proof.
  destruct path as [|j path]; [contradiction|].
  cbn [descend]. now rewrite child_save.
Qed.

Lemma updateAt_frame path f tree after
    (P : list InstanceId -> Env -> Env -> Prop) :
  (forall q e, P q e e) ->
  (forall node out, f node = Done out ->
     (forall j, child out j = child node j) /\
     P path (enter node) (enter out)) ->
  updateAt path f tree = Done after -> TreeFrame P tree after.
Proof.
  revert tree after P. induction path as [|j path IH]; intros tree after P Refl Step H q.
  - cbn [updateAt] in H. destruct (Step tree after H) as [C E].
    destruct q as [|k q]; [exact E|]. cbn [descend]. rewrite C.
    destruct (child tree k) as [sub|]; [destruct (descend q sub)|]; auto.
  - cbn [updateAt] in H. apply next_done in H. destruct H as [sub [C H]].
    apply require_done in C. apply next_done in H. destruct H as [mid [U H]].
    injection H as <-. destruct q as [|k q].
    + cbn [descend]. rewrite enter_install. apply Refl.
    + cbn [descend]. destruct (instance_id_eq_dec j k) as [<-|N].
      * rewrite C, child_install.
        eapply (IH sub mid (fun q => P (j :: q))); eauto.
      * rewrite sibling by exact N.
        destruct (child tree k) as [t|]; [destruct (descend q t)|]; auto.
Qed.

Lemma applyWrite_frame tree w after P :
  (forall q e, P q e e) ->
  (forall e out, store e (write_address w) (write_value w) = Done out ->
     P (write_path w) e (freshFrame out)) ->
  applyWrite tree w = Done after -> TreeFrame P tree after.
Proof.
  intros Refl Step H. eapply updateAt_frame; [exact Refl| |exact H].
  intros node out S. apply next_done in S. destruct S as [e [S E]].
  injection E as <-. split; [intro; apply child_save|].
  rewrite enter_save. now apply Step.
Qed.

Lemma applyEffect_frame ws tree after P :
  (forall q e, P q e e) ->
  (forall q e f g, P q e f -> P q f g -> P q e g) ->
  (forall w, In w ws -> forall e out,
     store e (write_address w) (write_value w) = Done out ->
     P (write_path w) e (freshFrame out)) ->
  applyEffect tree ws = Done after -> TreeFrame P tree after.
Proof.
  intros Refl Trans. revert tree after. induction ws as [|w ws IH]; intros tree after Step H.
  - cbn [applyEffect] in H. injection H as <-. intro q.
    destruct (descend q tree); auto.
  - cbn [applyEffect] in H. apply next_done in H. destruct H as [mid [W E]].
    pose proof (applyWrite_frame tree w mid P Refl (Step w (or_introl eq_refl)) W) as A.
    assert (B : TreeFrame P mid after).
    { eapply IH; [|exact E]. intros v I. apply Step. now right. }
    intro q. specialize (A q). specialize (B q).
    destruct (descend q tree), (descend q mid), (descend q after); cbn in *;
      try contradiction; eauto.
Qed.

Theorem applyEffect_skeleton tree ws after :
  applyEffect tree ws = Done after -> forall path,
  (exists node, descend path tree = Some node) <->
  (exists node, descend path after = Some node).
Proof.
  intro H. pose proof (applyEffect_frame ws tree after (fun _ _ _ => True)
    (fun _ _ => I) (fun _ _ _ _ _ _ => I)
    (fun _ _ _ _ _ => I) H) as F.
  intro path. specialize (F path).
  destruct (descend path tree), (descend path after); cbn in *;
    try contradiction; split; intros [n E]; try discriminate; eauto.
Qed.

Theorem applyEffect_presence_frame tree ws after s :
  applyEffect tree ws = Done after -> TreeFrame (PresenceFrame ws s) tree after.
Proof.
  intro H. eapply applyEffect_frame; [| | |exact H].
  - intros q e. split; auto.
  - intros q e f g [A B] [C D]. split; [auto|]. intro G.
    destruct (D G) as [F|Pub]; [exact (B F)|now right].
  - intros w InW e out S. destruct (store_presence_origin e (write_address w)
      (write_value w) out s S) as [Keep Origin]. split; [exact Keep|].
    intro O. destruct (Origin O) as [Old|[l L]]; [now left|].
    right. exists (write_value w), l.
    destruct w as [path a v]; cbn in *. now subst a.
Qed.

Theorem applyEffect_present_stays tree ws after path before node s :
  applyEffect tree ws = Done after ->
  descend path tree = Some before -> descend path after = Some node ->
  Present (enter before) s -> Present (enter node) s.
Proof.
  intros H A B. pose proof (applyEffect_presence_frame tree ws after s H path) as F.
  rewrite A, B in F. exact (proj1 F).
Qed.

Theorem applyEffect_missing_origin tree ws after path before node s :
  applyEffect tree ws = Done after ->
  descend path tree = Some before -> descend path after = Some node ->
  lookup (enter before) (InstanceSlot s) = None ->
  Present (enter node) s -> exists v, Publishes ws path s v.
Proof.
  intros H A B Missing Bound.
  pose proof (applyEffect_presence_frame tree ws after s H path) as F.
  rewrite A, B in F. destruct (proj2 F Bound) as [[v V]|Pub]; [congruence|exact Pub].
Qed.

(* Partial touches are defined by the actual prepared segment list, not a
   syntactic approximation of an address. *)
Definition NoSlotTouch s a v := match a with
  | RootAt _ k => k <> InstanceSlot s
  | _ => forall ps, prepare a v = Done ps ->
      forall p, In p ps -> slot (leaf (region p)) <> InstanceSlot s
  end.

Lemma deposit_slot_frame ps e out s :
  (forall p, In p ps -> slot (leaf (region p)) <> InstanceSlot s) ->
  deposit e ps = Done out ->
  lookup out (InstanceSlot s) = lookup e (InstanceSlot s).
Proof.
  revert e. induction ps as [|p ps IH]; intros e Off H; cbn [deposit] in H.
  - now injection H as <-.
  - apply next_done in H. destruct H as [mid [A B]].
    rewrite (IH mid ltac:(intros; apply Off; now right) B).
    apply deposited in A. destruct A as [x [_ [_ [_ [_ W]]]]].
    unfold writeLeaf in W.
    destruct (lookup e (slot (leaf (region p)))) as [v|]; [|discriminate].
    destruct (replaceLeaf _ _ _) as [z|]; [|discriminate].
    injection W as <-. apply lookup_other. apply Off. now left.
Qed.

Lemma store_slot_frame e a v out s : NoSlotTouch s a v ->
  store e a v = Done out ->
  lookup (freshFrame out) (InstanceSlot s) = lookup e (InstanceSlot s).
Proof.
  intros Off H. rewrite lookup_fresh.
  destruct a as [l k|l b u|l aa]; cbn [store] in H;
    apply next_done in H; destruct H as [x [A B]].
  - injection B as <-. apply lookup_other. exact Off.
  - eapply deposit_slot_frame; [eapply Off; exact A|exact B].
  - eapply deposit_slot_frame; [eapply Off; exact A|exact B].
Qed.

Theorem applyEffect_slot_frame tree ws after path before node s :
  (forall w, In w ws -> write_path w = path ->
     NoSlotTouch s (write_address w) (write_value w)) ->
  applyEffect tree ws = Done after ->
  descend path tree = Some before -> descend path after = Some node ->
  lookup (enter node) (InstanceSlot s) = lookup (enter before) (InstanceSlot s).
Proof.
  intros Off H A B.
  assert (F : TreeFrame (fun q e f => q = path ->
    lookup f (InstanceSlot s) = lookup e (InstanceSlot s)) tree after).
  { eapply applyEffect_frame; [| | |exact H].
    - auto.
    - intros q e f g E F Q. now rewrite (F Q), (E Q).
    - intros w W e out S Q. eapply store_slot_frame; [eapply Off; eauto|exact S]. }
  specialize (F path). rewrite A, B in F. now apply F.
Qed.

Lemma applyWrite_opaque etrs i tree w after path valid :
  OpenPath etrs i (write_path w) ->
  etrs (last path i) = Some valid ->
  applyWrite tree w = Done after -> descend path after = descend path tree.
Proof.
  destruct w as [wp a v]. unfold applyWrite; cbn.
  revert i tree after path. induction wp as [|j wp IH];
    intros i tree after path [O Rest] Opaque H.
  - cbn [updateAt] in H. apply next_done in H. destruct H as [e [_ H]].
    injection H as <-. apply descend_save. intro E. subst path. cbn in Opaque. congruence.
  - cbn [updateAt] in H. apply next_done in H. destruct H as [sub [C H]].
    apply require_done in C. apply next_done in H. destruct H as [mid [U H]].
    injection H as <-. destruct path as [|k path].
    + cbn in Opaque. congruence.
    + cbn [descend]. destruct (instance_id_eq_dec j k) as [<-|N].
      * rewrite child_install, C. eapply IH; eauto. now rewrite last_cons_default in Opaque.
      * now rewrite sibling by exact N.
Qed.

Theorem applyEffect_opaque d etrs i tree ws after path valid :
  Forall (WriteSafe d etrs i) ws ->
  etrs (last path i) = Some valid -> applyEffect tree ws = Done after ->
  descend path after = descend path tree.
Proof.
  intros Safe Opaque. revert tree after. induction Safe as [|w ws [Open Typed] Safe IH];
    intros tree after H; cbn [applyEffect] in H.
  - now injection H as <-.
  - apply next_done in H. destruct H as [mid [W E]].
    rewrite (IH mid after E). eapply applyWrite_opaque; eauto.
Qed.
