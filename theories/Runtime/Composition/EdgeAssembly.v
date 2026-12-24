From Stdlib Require Import List.
Require Import Cyclith.IR.IR.
Require Export Cyclith.Runtime.Edge.EdgePhase.
From Cyclith.Activation.Proofs Require Import StorageLaws Operands.
Require Import Cyclith.Runtime.Edge.ActivationOrder.
Import ListNotations.

Definition edgeChild d ext fuel h t j :=
  take x <- fetch (child t j); edgeTree d ext fuel h j x.
Definition mounted here (xs : list (InstanceId * HMap)) :=
  fold_right (fun kv t => install t (fst kv) (snd kv)) here xs.
Definition gather (f : InstanceId -> Result HMap) ids :=
  map (fun j => take u <- f j; Done (j,u)) ids.

Lemma mounted_success f ids pairs : gather f ids = map Done pairs ->
  forall here, variables (mounted here pairs) = variables here /\
    forall j, In j ids -> exists u, f j = Done u /\ child (mounted here pairs) j = Some u.
Proof.
  revert pairs. induction ids as [|j ids IH]; intros [|[k u] ps] H t; try discriminate.
  - split; [reflexivity|contradiction].
  - cbn [gather map] in H. destruct (f j) as [v| | | |] eqn:V; try discriminate.
    injection H as <- <- E. destruct (IH ps E t) as [L R].
    split; [change (variables (install (mounted t ps) j v) = variables t);
      destruct (mounted t ps); exact L|].
    intros i I. change (exists u, f i = Done u /\ child (install (mounted t ps) j v) i = Some u).
    destruct (instance_id_eq_dec j i) as [<-|Ne].
    + exists v. split; [exact V|apply child_install].
    + destruct I as [I|I]; [contradiction|]. destruct (R i I) as [w [W C]].
      exists w. rewrite sibling by assumption. auto.
Qed.

Lemma gather_complete f ids : (forall j, In j ids -> exists u, f j = Done u) ->
  exists pairs, gather f ids = map Done pairs.
Proof.
  induction ids as [|j ids IH]; intro H; [now exists []|].
  destruct (H j (or_introl eq_refl)) as [v V].
  destruct (IH (fun k M => H k (or_intror M))) as [ps E].
  exists ((j,v)::ps). unfold gather in *. cbn [map]. now rewrite V,E.
Qed.

Lemma next_next_pair {A} (x : Result A) (f : A -> Result HMap) (j : InstanceId) :
  (take t <- x; take u <- f t; Done (j,u)) =
  (take u <- (take t <- x; f t); Done (j,u)).
Proof. destruct x; reflexivity. Qed.

Lemma edge_assembly d ext n h j t e u : ext j = None -> entry d j = Some e ->
  (edgeTree d ext (S n) h j t = Done u <-> exists here pairs,
    edgeLocal d j h t = Done here /\
    gather (edgeChild d ext n h t) (selected_children e) = map Done pairs /\ u = mounted here pairs).
Proof.
  intros X E. cbn [edgeTree]. rewrite X,E.
  assert (M : map (fun k => take snapshot <- fetch (child t k);
    take update <- edgeTree d ext n h k snapshot; Done (k,update)) (selected_children e) =
    gather (edgeChild d ext n h t) (selected_children e)).
  { apply map_ext. intro k. apply next_next_pair. }
  rewrite M. split.
  - intro R. apply next_done in R as [xs [A R]]. apply activation_aggregate_inv in A.
    destruct xs as [|[k v] xs]; [discriminate|]. cbn [map] in A. injection A as H B.
    apply next_done in H as [w [W H]]. injection H as <- <-. injection R as <-.
    exists w,xs. auto.
  - intros [w [xs [W [B ->]]]]. rewrite W,B. cbn [next].
    cbn [aggregate]. now rewrite aggregate_done.
Qed.
