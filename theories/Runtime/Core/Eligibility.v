From Stdlib Require Import List Bool Arith Lia.
Require Import Cyclith.Runtime.Core.Initial.
Require Import Cyclith.Runtime.Comb.CombOriginComplete.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Check.
Import ListNotations.

Lemma eligible_local_complete d i :
  (forall s, EdgeWritten d i s -> ~ CombWritten d s) -> routeALocalb d i = true.
Proof.
  intro H. unfold routeALocalb, routeALocalbWith.
  apply forallb_forall. intros [pid p] P; cbn.
  destruct (instance_id_eq_dec (process_owner p) i) as [O|O]; [|reflexivity].
  apply forallb_forall. intros span S. apply negb_true_iff.
  destruct (writtenb (combWrittenMap d) (storage span)) eqn:C; [|reflexivity].
  exfalso. apply combWrittenMap_exact in C. apply (H (storage span)); [|exact C].
  exists (pid,p), span. auto.
Qed.

(* A certified height is used only to keep the root-to-current prefix
   distinct. It is not an extra runtime checker or design assumption. *)
Inductive EligibleLevel d : InstanceId -> nat -> Prop :=
| EligibleRoot i e : entry d i = Some e -> instance_parent e = None -> EligibleLevel d i 0
| EligibleChild i e p n : entry d i = Some e -> instance_parent e = Some p ->
    EligibleLevel d p n -> EligibleLevel d i (S n).

Lemma eligible_level_unique d i n : EligibleLevel d i n ->
  forall m, EligibleLevel d i m -> n = m.
Proof.
  induction 1 as [i e E P|i e p n E P L IH]; intros m M; inversion M; subst;
    try congruence.
  assert (e = e0) by congruence. subst e0.
  assert (p = p0) by congruence. subst p0. f_equal. now apply IH.
Qed.

Lemma eligible_level_exists d (V : StaticValid d) i :
  ReachesRoot (instance_table d) instance_parent i -> exists n, EligibleLevel d i n.
Proof.
  induction 1 as [i e E P|i e p E P R [n L]].
  - exists 0. eapply EligibleRoot; [|exact P].
    now apply (lookup_spec instance_id_eq_dec _ _ _ (origin_instance_unique d V)).
  - exists (S n). eapply EligibleChild; [|exact P|exact L].
    now apply (lookup_spec instance_id_eq_dec _ _ _ (origin_instance_unique d V)).
Qed.

Theorem eligible_check_complete d external : StaticValid d ->
  RouteAEligible d external (rootInstance d) ->
  routeAEligibleb d external (List.length (instance_table d)) (rootInstance d) = true.
Proof.
  intros V R.
  assert (RootRow : exists e, entry d (rootInstance d) = Some e).
  { assert (W : Forall (fun i => HasRow (instance_table d) i
       (fun e => instance_parent e = None)) (roots d)).
    { pose proof (origin_wf d V) as W. unfold WF, WFHierarchy in W. tauto. }
    destruct (proj1 (Forall_forall _ _) W (rootInstance d) (or_introl eq_refl))
      as [e [E P]]. exists e.
    now apply (lookup_spec instance_id_eq_dec _ _ _ (origin_instance_unique d V)). }
  destruct RootRow as [root Root].
  assert (Reach : ReachesRoot (instance_table d) instance_parent (rootInstance d)).
  { pose proof (origin_wf d V) as W.
    assert (I : Forall (fun r => InstanceOK d (fst r) (snd r)) (instance_table d)).
    { unfold WF, WFHierarchy in W. tauto. }
    apply lookup_in in Root.
    exact (proj1 (proj1 (Forall_forall _ _) I _ Root)). }
  destruct (eligible_level_exists d V _ Reach) as [h Level].
  assert (Go : forall fuel i h prefix,
    EligibleLevel d i h -> RouteAEligible d external i ->
    NoDup prefix -> incl prefix (map fst (instance_table d)) ->
    (forall j, In j prefix -> exists k, EligibleLevel d j k /\ k < h) ->
    length (instance_table d) <= fuel + length prefix ->
    routeAEligibleb d external fuel i = true).
  { clear h Level Reach root Root R. induction fuel as [|fuel IH]; intros i h prefix L A ND Inc Before Bound;
      inversion A as [valid Ext|e Ext Entry Local Children]; subst.
    - cbn [routeAEligibleb routeAEligiblebWith]. now rewrite Ext.
    - assert (Fresh : ~ In i prefix).
      { intro M. destruct (Before i M) as [k [K Lt]].
        pose proof (eligible_level_unique d i h L k K). lia. }
      assert (Inc' : incl (i :: prefix) (map fst (instance_table d))).
      { intros j [<-|M]; [|now apply Inc].
        apply lookup_in in Entry. apply in_map_iff. exists (i,e). auto. }
      pose proof (NoDup_incl_length (NoDup_cons i Fresh ND) Inc') as Size.
      rewrite length_map in Size. cbn in Size. lia.
    - cbn [routeAEligibleb routeAEligiblebWith]. now rewrite Ext.
    - change (match external i with Some _ => true | None =>
        match entry d i with Some en => routeALocalb d i &&
          forallb (routeAEligibleb d external fuel) (selected_children en)
        | None => false end end = true).
      rewrite Ext, Entry, (eligible_local_complete d i Local). cbn.
      apply forallb_forall. intros j J.
      destruct (origin_child d V i e j Entry J) as [sub [Sub Parent]].
      assert (Fresh : ~ In i prefix).
      { intro M. destruct (Before i M) as [k [K Lt]].
        pose proof (eligible_level_unique d i h L k K). lia. }
      eapply (IH j (S h) (i :: prefix)).
      + eapply EligibleChild; eauto.
      + now apply Children.
      + now constructor.
      + intros k [<-|M]; [|now apply Inc].
        apply lookup_in in Entry. apply in_map_iff. exists (i,e). auto.
      + intros k [<-|M].
        * exists h. auto.
        * destruct (Before k M) as [n [N Lt]]. exists n. split; [exact N|lia].
      + cbn. lia. }
  eapply (Go _ _ h []).
  - exact Level.
  - exact R.
  - constructor.
  - intros j J. contradiction.
  - intros j J. contradiction.
  - cbn. lia.
Qed.

Theorem initialMaskedCycle_routeA_closed d clocks external inputs flops :
  StaticValid d -> RouteAEligible d external (rootInstance d) ->
  initialMaskedCycle d clocks external inputs flops =
    (take state <- initialCycle d clocks external inputs flops;
      Done (mkPartialHMap state emptyTree)).
Proof.
  intros V E. apply initialMaskedCycle_routeA_agreement.
  now apply eligible_check_complete.
Qed.
