From Stdlib Require Import List.
From Cyclith Require Import IR.IR.
Require Export Cyclith.Runtime.Composition.Correspondence.
Import ListNotations.

Definition Architecture := InstanceId -> Implementation.
Definition CertifiedCut rt (spec : Architecture) := Interfaces rt /\
  forall j c, concrete_imports rt j = Some c ->
    CertifiedAt (concrete_design rt) (concrete_clocks rt) j c (spec j).
Definition SlotIso rt (spec : Architecture) j := childIso (concrete_design rt) j (spec j).

(* A flat trace can be cut at a call only if its actual non-clock inputs
   suffice in isolation. [FlatAt] checks this by replaying the subtree from
   its OWN old flops, with no parent drivers, including for a closed default.
   A parent cannot assume that the callee succeeds outside its decoded Pre. *)
Definition AdmissibleCall rt (spec : Architecture) f flat j c path i s :=
  let a := spec j in
  childDomain a i s /\
  PortsEqual (mtrs_inputs (imported_mtrs c)) (local_inputs a) i (localInput a c i) /\
  exists old settled, descend (path ++ [j]) f = Some old /\
    descend (path ++ [j]) flat = Some settled /\ SlotIso rt spec j s old /\
    FlatAt (concrete_design rt) (concrete_clocks rt) j (localInput a c i) old settled.

Theorem flat_call_replacement rt spec f flat j c path i s :
  CertifiedCut rt spec -> concrete_imports rt j = Some c ->
  AdmissibleCall rt spec f flat j c path i s ->
  exists old settled v y k,
    descend (path ++ [j]) f = Some old /\ descend (path ++ [j]) flat = Some settled /\
    flatResponse (concrete_design rt) j path flat = Done (local_outputs (spec j),y) /\
    edgeTree (concrete_design rt) (fun _ => None)
      (length (instance_table (concrete_design rt))) k j settled = Done v /\
    PortsEqual (mtrs_outputs (imported_mtrs c)) (local_outputs (spec j))
      (snd (mtrs_func (imported_mtrs c) i s)) y /\
    SlotIso rt spec j (trsT s (fst (mtrs_func (imported_mtrs c) i s))) (trsT old v).
Proof.
  intros [_ Cert] C [D [Inputs [old [settled [O [S [Iso Local]]]]]]].
  specialize (Cert _ _ C). destruct (certified_replacement _ _ _ _ _ _ _ _
    Cert D Iso Inputs) as [v [y [[t [k [ports [At [Desc [Edge Out]]]]]] [Values Next]]]].
  assert (t = settled) by (eapply FlatAt_unique; eassumption). subst t.
  destruct Cert as [_ [_ B _]]. pose proof (target_outputs _ _ _ _ _ _ _ _ B) as P.
  assert (ports = local_outputs (spec j)) by congruence. subst ports.
  exists old,settled,v,y,k. split; [exact O|]. split; [exact S|].
  split; [|auto]. unfold flatResponse. rewrite S,P. cbn [require next]. now rewrite Out.
Qed.

Theorem certified_responses rt spec f flat h : CertifiedCut rt spec ->
  ResponseLaw rt flat h (AdmissibleCall rt spec f flat).
Proof.
  intros Cert j c path i s C Call. destruct (flat_call_replacement _ _ _ _ _ _ _ _ _
    Cert C Call) as [old [settled [v [y [k [_ [_ [F [_ [O _]]]]]]]]]].
  exists (local_outputs (spec j)),y. split; [exact F|]. intros owner x e.
  unfold release. now rewrite (externalOutput_ports_equal _ _ _ _ _ _ _ _ _ _ _ O).
Qed.

(* The height of the last successful Jacobi barrier can be used for the
   external calls at the edge. The edge itself may use a larger height. *)
Definition CutDelivery rt h gated f flat j bo fo bs fs := exists c path i,
  Delivered rt h gated j c path i bo /\ bs = bo /\
  descend (path ++ [j]) f = Some fo /\ descend (path ++ [j]) flat = Some fs.

Lemma delivered_admissible rt h t P j c path i s : CallsAt rt h t P ->
  Delivered rt h t j c path i s -> P j c path i s.
Proof.
  intros Calls [owner [x [e [args [C [F [X [S [E [A ->]]]]]]]]]].
  specialize (Calls _ (proj1 (find_some _ _ F))). unfold CallAt in Calls.
  cbn [driver_body driver_path] in Calls. now rewrite C,X,E,S,A in Calls.
Qed.

Theorem certified_cut_update rt spec f flat h gated j bo fo bs fs n k u :
  CertifiedCut rt spec -> CallsAt rt h gated (AdmissibleCall rt spec f flat) ->
  singleRound (cycleComb rt emptyTree emptyTree) h gated = Done (Build_Round gated false) ->
  h <= k -> CutDelivery rt h gated f flat j bo fo bs fs ->
  edgeTree (concrete_design rt) (fun _ => None) n k j fs = Done u ->
  exists v, concreteExternal rt k gated j = Some (Done v) /\
    SlotIso rt spec j (trsT bo v) (trsT fo u).
Proof.
  intros Cert Calls Fix L [c [path [i [Delivery [_ [Old Flat]]]]]] Edge.
  pose proof (delivered_admissible _ _ _ _ _ _ _ _ _ Calls Delivery) as D.
  pose proof (delivered_update _ _ _ _ _ _ _ _ (proj1 Cert) Delivery Fix) as Update.
  destruct (flat_call_replacement _ _ _ _ _ _ _ _ _ Cert
    ltac:(destruct Delivery as [? [? [? [? [C _]]]]]; exact C) D)
    as [old [settled [v [y [m [O [S [_ [V [_ N]]]]]]]]]].
  assert (old=fo) by congruence. assert (settled=fs) by congruence. subst old settled.
  assert (u=v) by (eapply flat_edge_unique; eassumption). subst u.
  eexists. split; [eapply concreteExternal_success_upward; [exact L|exact Update]|exact N].
Qed.
