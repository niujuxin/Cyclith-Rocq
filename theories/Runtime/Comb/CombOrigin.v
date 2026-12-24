From Stdlib Require Import List Bool.
Require Export Cyclith.Runtime.Comb.CombEnumeration.
Require Import Cyclith.Runtime.Comb.ExternalComb.
Require Export Cyclith.Check.Check.
Import ListNotations.

Lemma origin_indexed_member {A} (xs : list A) x start : In x xs ->
  exists n, In (n,x) (combine (seq start (length xs)) xs).
Proof.
  revert start. induction xs as [|y ys IH]; intros start M; [contradiction|].
  cbn. destruct M as [<-|M].
  - exists start. now left.
  - destruct (IH (S start) M) as [n N]. exists n. now right.
Qed.

Section Origin.
Context (d : TypedDesign) (valid : StaticValid d).

Lemma origin_wf : WF d.
Proof. exact (proj1 valid). Qed.
Lemma origin_instance_unique : UniqueKeys (instance_table d).
Proof. pose proof origin_wf as H. unfold WF, WFTables in H. tauto. Qed.
Lemma origin_port_unique : UniqueKeys (port_table d).
Proof. pose proof origin_wf as H. unfold WF, WFTables in H. tauto. Qed.
Lemma origin_process_unique : UniqueKeys (process_table d).
Proof. pose proof origin_wf as H. unfold WF, WFTables in H. tauto. Qed.

Lemma origin_instance owner e : entry d owner = Some e -> WFInstance d owner e.
Proof.
  intro E. apply lookup_in in E.
  assert (H : Forall (fun r => WFInstance d (fst r) (snd r)) (instance_table d)).
  { pose proof origin_wf as H. unfold WF in H. tauto. }
  exact (proj1 (Forall_forall _ _) H (owner,e) E).
Qed.

Lemma origin_port id p :
  table_lookup port_id_eq_dec id (port_table d) = Some p -> WFPort d id p.
Proof.
  intro E. apply lookup_in in E.
  assert (H : Forall (fun r => WFPort d (fst r) (snd r)) (port_table d)).
  { pose proof origin_wf as H. unfold WF in H. tauto. }
  exact (proj1 (Forall_forall _ _) H (id,p) E).
Qed.

Lemma origin_child owner e child : entry d owner = Some e ->
  In child (selected_children e) ->
  exists sub, entry d child = Some sub /\ instance_parent sub = Some owner.
Proof.
  intros E M.
  assert (H : Forall (fun r => InstanceOK d (fst r) (snd r)) (instance_table d)).
  { pose proof origin_wf as H. unfold WF, WFHierarchy in H. tauto. }
  apply lookup_in in E.
  pose proof (proj1 (Forall_forall _ _) H (owner,e) E) as I.
  cbn in I. unfold InstanceOK in I.
  destruct I as [_ [_ [_ [C _]]]].
  destruct (proj1 (Forall_forall _ _) C child M) as [sub [R P]].
  exists sub. split; [|exact P].
  apply (lookup_spec instance_id_eq_dec _ _ _ origin_instance_unique). exact R.
Qed.

Lemma origin_item owner e item : entry d owner = Some e ->
  In item (instance_items e) -> ItemOK d owner item.
Proof.
  intros E M. pose proof (origin_instance _ _ E) as H.
  unfold WFInstance in H. destruct H as [_ [_ [_ [_ [_ [_ H]]]]]].
  exact (proj1 (Forall_forall _ _) H item M).
Qed.

Lemma origin_association owner child sub a p :
  entry d child = Some sub -> instance_parent sub = Some owner ->
  In a (associations sub) ->
  table_lookup port_id_eq_dec (associated_port a) (port_table d) = Some p ->
  port_owner p = child /\ WFPort d (associated_port a) p /\
  BindingOK d owner p (association_binding a) /\
  In (associated_port a,p,association_binding a) (connections d).
Proof.
  intros S P M L. pose proof (origin_instance _ _ S) as W.
  unfold WFInstance in W. destruct W as [_ [_ [Ports [W _]]]].
  unfold Wiring in W. rewrite P in W. destruct W as [Ids Bindings].
  assert (PM : In (associated_port a) (instance_ports sub)).
  { rewrite <- Ids. apply in_map. exact M. }
  destruct (proj1 (Forall_forall _ _) Ports _ PM) as [q [Q O]].
  apply (lookup_spec port_id_eq_dec _ _ _ origin_port_unique) in Q.
  assert (q = p) by congruence. subst q.
  clear Q. destruct (proj1 (Forall_forall _ _) Bindings _ M) as [q [Q B]].
  apply (lookup_spec port_id_eq_dec _ _ _ origin_port_unique) in Q.
  assert (q = p) by congruence. subst q.
  split; [exact O|]. split; [now apply origin_port|]. split; [exact B|].
  unfold connections. apply in_flat_map. exists (child,sub).
  split; [now apply lookup_in in S|]. cbn. apply in_flat_map.
  exists a. split; [exact M|]. rewrite L. now left.
Qed.

Lemma origin_continuous_row owner e c : entry d owner = Some e ->
  In (ContinuousItem c) (instance_items e) ->
  exists row, In (row,c) (continuousItems d).
Proof.
  intros E M. unfold continuousItems. apply lookup_in in E.
  destruct (origin_indexed_member _ _ 0 M) as [n N].
  exists (ContinuousRow owner n (occurrence (continuous_ann c))).
  apply in_flat_map. exists (owner,e). split; [exact E|]. cbn.
  apply in_flat_map. exists (n,ContinuousItem c). split; [|now left].
  exact N.
Qed.

Definition StaticDriverOrigin (clocks : list SymbolId) (external : InstanceId -> bool)
    (owner : InstanceId) (body : CombDriver) : Prop :=
  match body with
  | ContinuousDriver actual c => actual = owner /\
      (exists row, In (row,c) (continuousItems d)) /\
      Driver d (InstanceOwner owner) (continuous_target c) (exprType (continuous_value c))
  | ProcessDriver id => exists p,
      In (id,p) (process_table d) /\ process_owner p = owner /\ combProcess p = true
  | InputDriver parent child id binding => parent = owner /\ external child = false /\
      exists sub a p, entry d child = Some sub /\ instance_parent sub = Some owner /\
      In a (associations sub) /\ associated_port a = id /\ association_binding a = binding /\
      table_lookup port_id_eq_dec id (port_table d) = Some p /\
      port_owner p = child /\ port_direction p = PortInput /\ WFPort d id p /\
      BindingOK d owner p binding /\ In (id,p,binding) (connections d)
  | OutputDriver parent child id binding => parent = owner /\ external child = false /\
      exists sub a p, entry d child = Some sub /\ instance_parent sub = Some owner /\
      In a (associations sub) /\ associated_port a = id /\ association_binding a = binding /\
      table_lookup port_id_eq_dec id (port_table d) = Some p /\
      port_owner p = child /\ port_direction p = PortOutput /\ WFPort d id p /\
      BindingOK d owner p binding /\ In (id,p,binding) (connections d) /\
      (forall target context, binding = OutputValue target context ->
        exists shape, WFTarget d (InstanceOwner owner) target shape)
  | ExternalDriver parent child => parent = owner /\ external child = true /\
      exists e sub, entry d owner = Some e /\ In child (selected_children e) /\
        entry d child = Some sub /\ instance_parent sub = Some owner
  end.

Lemma enumeratedBody_static clocks external owner e body :
  entry d owner = Some e -> EnumeratedBody d clocks external owner e body ->
  StaticDriverOrigin clocks external owner body.
Proof.
  intros E B. inversion B; subst; cbn [StaticDriverOrigin].
  - split; [reflexivity|]. split; [eapply origin_continuous_row; eauto|].
    pose proof (origin_item _ _ _ E H) as I. exact (proj1 I).
  - pose proof (origin_item _ _ _ E H) as I. cbn [ItemOK] in I.
    destruct I as [q [Q O]].
    apply (lookup_spec process_id_eq_dec _ _ _ origin_process_unique) in Q.
    assert (q = p) by congruence. subst q.
    exists p. repeat split; auto. now apply lookup_in in H0.
  - destruct (origin_child _ _ _ E H) as [sub' [S P]].
    assert (sub' = sub) by congruence. subst sub'.
    unfold associationDriver in H3.
    destruct (table_lookup port_id_eq_dec (associated_port a) (port_table d)) as [p|] eqn:L;
      [|contradiction].
    destruct (origin_association _ _ _ _ _ H1 P H2 L) as [O [W [K C]]].
    destruct (port_direction p) eqn:D; destruct (association_binding a) eqn:A;
      try contradiction;
      try (destruct (memberb symbol_id_eq_dec (port_internal p) clocks); [contradiction|]);
      destruct H3 as [<-|[]]; cbn [StaticDriverOrigin]; rewrite O.
    all: split; [reflexivity|split; [exact H0|]].
    all: exists sub,a,p; repeat first [assumption | reflexivity | apply conj].
    intros tgt ctx T. inversion T; subst.
    unfold BindingOK in K. rewrite D in K. cbn in K.
    exact (proj1 (proj2 K)).
  - split; [reflexivity|]. split; [assumption|].
    destruct (origin_child _ _ _ E H) as [sub [S P]].
    exists e,sub. auto.
Qed.

Theorem enumerateDrivers_static_origin clocks external driver :
  In driver (enumerateDrivers d clocks external) ->
  StaticDriverOrigin clocks external
    (last (driver_path driver) (rootInstance d)) (driver_body driver).
Proof.
  intro M. destruct (enumerateDrivers_origin _ _ _ _ M) as [e [_ [E B]]].
  eapply enumeratedBody_static; eauto.
Qed.
End Origin.
