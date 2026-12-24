From Stdlib Require Import List Bool.
Require Export Cyclith.Runtime.Comb.CombOrigin.
Require Export Cyclith.Runtime.Comb.ExternalComb.
Import ListNotations.

Lemma bindingFor_origin e id binding : bindingFor e id = Some binding ->
  exists a, In a (associations e) /\ associated_port a = id /\
    association_binding a = binding.
Proof.
  unfold bindingFor. destruct (find _ _) as [a|] eqn:F; cbn; [|discriminate].
  intro E. inversion E; subst binding. apply find_some in F.
  destruct F as [M T]. destruct (port_id_eq_dec (associated_port a) id);
    [exists a; auto|discriminate].
Qed.

Lemma dataOutputs_origin d child id p : In (id,p) (dataOutputs d child) ->
  In (id,p) (port_table d) /\ port_owner p = child /\ port_direction p = PortOutput.
Proof.
  unfold dataOutputs. rewrite filter_In. intros [M T]. cbn in T.
  destruct (instance_id_eq_dec (port_owner p) child); [|discriminate].
  destruct (port_direction p); [discriminate|auto].
Qed.

Theorem external_output_binding_origin d (valid : StaticValid d)
    parent child sub id p binding :
  entry d child = Some sub -> instance_parent sub = Some parent ->
  In (id,p) (dataOutputs d child) -> bindingFor sub id = Some binding ->
  port_owner p = child /\ port_direction p = PortOutput /\ WFPort d id p /\
  BindingOK d parent p binding /\ In (id,p,binding) (connections d) /\
  (forall target context, binding = OutputValue target context ->
    exists shape, WFTarget d (InstanceOwner parent) target shape).
Proof.
  intros S P M F.
  destruct (dataOutputs_origin _ _ _ _ M) as [R [O D]].
  destruct (bindingFor_origin _ _ _ F) as [a [A [I B]]].
  assert (L : table_lookup port_id_eq_dec id (port_table d) = Some p).
  { apply (lookup_spec port_id_eq_dec _ _ _ (origin_port_unique d valid)). exact R. }
  assert (LA : table_lookup port_id_eq_dec (associated_port a) (port_table d) = Some p)
    by now rewrite I.
  destruct (origin_association d valid _ _ _ _ _ S P A LA) as [_ [W [K C]]].
  rewrite I,B in *. repeat first [assumption | apply conj].
  intros target context T. subst binding.
  unfold BindingOK in K. rewrite D,T in K. exact (proj1 (proj2 K)).
Qed.

(* This combines the external-driver eliminator with the exact static rows
   consumed by externalCall's map of externalOutput. OpenOutput rows are
   legitimate successful no-ops; the target obligation applies to writes. *)
Theorem enumerated_external_output_origin d (valid : StaticValid d)
    clocks external driver parent child sub id p binding :
  In driver (enumerateDrivers d clocks external) ->
  driver_body driver = ExternalDriver parent child ->
  entry d child = Some sub -> In (id,p) (dataOutputs d child) ->
  bindingFor sub id = Some binding ->
  parent = last (driver_path driver) (rootInstance d) /\ external child = true /\
  instance_parent sub = Some parent /\ port_owner p = child /\
  port_direction p = PortOutput /\ WFPort d id p /\
  BindingOK d parent p binding /\ In (id,p,binding) (connections d) /\
  (forall target context, binding = OutputValue target context ->
    exists shape, WFTarget d (InstanceOwner parent) target shape).
Proof.
  intros M B S R F.
  pose proof (enumerateDrivers_static_origin d valid _ _ _ M) as O.
  rewrite B in O. cbn [StaticDriverOrigin] in O.
  destruct O as [Owner [X [e [sub' [E [C [S' P]]]]]]].
  assert (sub' = sub) by congruence. subst sub'. rewrite <- Owner in P.
  split; [exact Owner|]. split; [exact X|]. split; [exact P|].
  eapply external_output_binding_origin; eauto.
Qed.
