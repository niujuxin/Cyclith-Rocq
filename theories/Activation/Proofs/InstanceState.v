From Stdlib Require Import Lia.
Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Spec.Storage Cyclith.Activation.Spec.Claims.
Require Import Cyclith.Activation.Proofs.StorageLaws.
Import ListNotations.

Section InstanceState.
Context (d : TypedDesign).
Lemma enter_fits i m : TreeFits d i m -> EnvFits d i (enter m).
Proof. intros []; assumption. Qed.
Lemma child_fits i m j t : TreeFits d i m -> child m j = Some t -> TreeFits d j t.
Proof. intros [e E V C H]. apply H. Qed.
Lemma save_fits i m v : TreeFits d i m -> EnvFits d i v -> TreeFits d i (save m v).
Proof.
  intros [e E V C H] F. eapply FitsNode; [exact E| | |].
  - rewrite enter_save. now apply fresh_fits.
  - intro j. now setoid_rewrite child_save.
  - intros j t. rewrite child_save. apply H.
Qed.
Lemma install_fits i m j t : TreeFits d i m -> (exists old, child m j = Some old) ->
  TreeFits d j t -> TreeFits d i (install m j t).
Proof.
  intros [e E V C H] A T. eapply FitsNode; [exact E|now rewrite enter_install| |].
  - intro k. rewrite C. destruct (instance_id_eq_dec j k) as [<-|D].
    + split; [intro; exists t; apply child_install|auto].
    + now setoid_rewrite (sibling m j k t D).
  - intros k u. destruct (instance_id_eq_dec j k) as [<-|D].
    + rewrite child_install. now intros [= <-].
    + rewrite sibling by assumption. apply H.
Qed.

End InstanceState.

Lemma selected_path : SelectedPath.
Proof.
  unfold SelectedPath. intros d i m path k.
  intros F P. revert m F. induction P as [i|i e j rest k E J P IH]; intros m F.
  - now exists m.
  - destruct F as [a A V C H]. assert (a = e) by congruence. subst a.
    apply C in J as [t T]. cbn [descend]. rewrite T. apply IH. eauto.
Qed.
Lemma descend_selected : DescendSelected.
Proof.
  unfold DescendSelected. intros d i m path t.
  revert i m. induction path as [|j rest IH]; intros i m F; cbn [descend].
  - intros [= <-]. exists i. split; [constructor|assumption].
  - destruct F as [e E V C H]. destruct (child m j) as [u|] eqn:U; [|discriminate].
    intro R. destruct (IH j u (H j u U) R) as [k [P T]]. exists k. split; [|assumption].
    eapply Below; [exact E|apply C; eauto|exact P].
Qed.

Section Skeleton.
Context (d : TypedDesign).
Local Lemma populate_spec ids f m : populate ids f = Some m ->
  enter m = emptyEnv /\
  (forall j, In j ids <-> exists t, child m j = Some t) /\
  (forall j t, child m j = Some t -> f j = Some t).
Proof.
  revert m. induction ids as [|j ids IH]; intros m; cbn [populate].
  - intros [= <-]. split; [reflexivity|]. split.
    + intro k. split; [contradiction|intros [t H]; rewrite child_empty in H; discriminate].
    + intros k t. rewrite child_empty. discriminate.
  - destruct (f j) as [t|] eqn:T, (populate ids f) as [v|] eqn:V; try discriminate.
    intros [= <-]. destruct (IH v eq_refl) as [A [C H]]. rewrite enter_install. split; [exact A|].
    split.
    + intro k. cbn [In]. destruct (instance_id_eq_dec j k) as [<-|D].
      * split; [intro; exists t; apply child_install|auto].
      * setoid_rewrite (sibling v j k t D). rewrite <- C. tauto.
    + intros k u. destruct (instance_id_eq_dec j k) as [<-|D].
      * rewrite child_install. now intros [= <-].
      * rewrite sibling by assumption. apply H.
Qed.
Lemma skeleton_sound n i m : skeleton d n i = Some m -> TreeFits d i m.
Proof.
  revert i m. induction n as [|n IH]; intros i m; cbn [skeleton]; [discriminate|].
  destruct (entry d i) as [e|] eqn:E; [|discriminate].
  intro P. apply populate_spec in P as [A [C H]]. eapply FitsNode; [exact E| |exact C|].
  - rewrite A. apply empty_fits.
  - intros j t U. apply IH. now apply H.
Qed.

Local Lemma populate_total (ids : list InstanceId) (f : InstanceId -> option HMap) : (forall j, In j ids -> exists t, f j = Some t) ->
  exists m, populate ids f = Some m.
Proof.
  induction ids as [|j ids IH]; intro H; [now exists emptyTree|].
  destruct (H j (or_introl eq_refl)) as [t T].
  destruct (IH (fun k K => H k (or_intror K))) as [m M].
  cbn [populate]. rewrite T,M. eauto.
Qed.

(* Ancestors form a parent-closed list. A selected child has the current
   instance as its unique parent, so cannot already be in this list. *)
Definition ClosedAbove (seen : list InstanceId) := forall i, In i seen ->
  exists e, entry d i = Some e /\
    match instance_parent e with None => True | Some p => In p seen end.

Lemma skeleton_total (W : WF d) n seen i e :
  NoDup seen -> incl seen (map fst (instance_table d)) -> ClosedAbove seen ->
  ~ In i seen -> entry d i = Some e ->
  (match instance_parent e with None => True | Some p => In p seen end) ->
  List.length (instance_table d) <= n + List.length seen ->
  exists m, skeleton d n i = Some m.
Proof.
  destruct W as [T [_ [H _]]]. unfold WFTables in T.
  assert (U : UniqueKeys (instance_table d)) by tauto.
  destruct H as [_ [_ [H _]]]. rewrite Forall_forall in H.
  revert seen i e. induction n as [|n IH]; intros seen i e N L C D E P B.
  all: assert (M : In (i,e) (instance_table d)) by (eapply lookup_in; exact E).
  all: assert (K : incl (i :: seen) (map fst (instance_table d)))
    by (apply incl_cons; [exact (in_map fst _ (i,e) M)|exact L]).
  - pose proof (NoDup_incl_length (NoDup_cons i D N) K) as A.
    rewrite length_map in A. cbn in A. lia.
  - cbn [skeleton]. rewrite E. apply populate_total. intros j J.
    specialize (H (i,e) M). destruct H as [_ [_ [_ [A _]]]].
    rewrite Forall_forall in A. destruct (A j J) as [c [R Q]]. cbn [fst] in Q.
    assert (F : entry d j = Some c) by (apply (lookup_spec instance_id_eq_dec _ _ _ U); exact R).
    eapply IH with (seen := i :: seen) (e := c); [constructor; assumption|exact K| | |exact F| |].
    + intros k [<-|X].
      * exists e. split; [exact E|]. destruct (instance_parent e); cbn in *; auto.
      * destruct (C k X) as [v [V Y]]. exists v. split; [exact V|].
        destruct (instance_parent v); cbn in *; auto.
    + intros [S|X].
      * subst j. assert (e = c) by congruence. subst c. rewrite Q in P. contradiction.
      * destruct (C j X) as [v [V Y]]. assert (v = c) by congruence. subst v. rewrite Q in Y. contradiction.
    + rewrite Q. now left.
    + cbn. lia.
Qed.

End Skeleton.

Theorem initialTree_root : InitialTreeRoot.
Proof.
  unfold InitialTreeRoot. intros d i.
  intros W R. pose proof W as [T [_ [[_ [A _]] _]]]. rewrite Forall_forall in A.
  destruct (A i R) as [e [M P]]. unfold WFTables in T.
  assert (U : UniqueKeys (instance_table d)) by tauto.
  apply (lookup_spec instance_id_eq_dec _ _ _ U) in M.
  assert (B : exists m, initialTree d i = Some m).
  { unfold initialTree. eapply skeleton_total with (seen := []) (e := e);
      [exact W|constructor|intros k X; contradiction|intros k X; contradiction|intro X; contradiction|exact M|now rewrite P|cbn; lia]. }
  destruct B as [m E]. exists m. split; [exact E|now apply (skeleton_sound d (List.length (instance_table d)))].
Qed.
