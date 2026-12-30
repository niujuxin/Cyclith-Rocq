From Stdlib Require Import List Bool.
From Cyclith Require Import Check.Check.
From Cyclith.Runtime Require Export Cycle.MTrsBase.
From Cyclith.Runtime Require Import Comb.ExternalComb Comb.ConcreteCombBase.
Import ListNotations.

(* A syntax-only decidable sufficient condition.  No path-feasibility,
   successful execution, interface binding or semantic equality occurs in
   this test. Inspect all branches, loop headers and function bodies. *)
Definition wholeTarget t := match t with LSymbol _ _ => true | _ => false end.
Definition wholeSite site := match site with
  | Store _ target => wholeTarget target
  | Observe _ => true end.
Definition wholeBody s := forallb wholeSite (sites s).
Definition wholeBinding a := match association_binding a with
  | OutputValue target _ => wholeTarget target
  | _ => true end.
Definition wholeInstance e :=
  forallb wholeBinding (associations e) &&
  forallb (fun item => match item with
    | ContinuousItem c => wholeTarget (continuous_target c)
    | _ => true end) (instance_items e).
Definition wholeStorage d :=
  forallb (fun p => wholeBody (process_body (snd p))) (process_table d) &&
  forallb (fun f => wholeBody (function_body (snd f))) (function_table d) &&
  forallb (fun i => wholeInstance (snd i)) (instance_table d).
Definition cycleChecks imports := checkedRecognizers (importedChecks imports).
Definition inlinePure d imports := routeAEligibleb d (cycleChecks imports)
  (List.length (instance_table d)) (rootInstance d).
Definition RouteALegacyFragment rt :=
  let d := concrete_design rt in
  RouteAEligible d (cycleChecks (concrete_imports rt)) (rootInstance d) /\
  wholeStorage d = true.

Lemma wholeBody_store body k t : wholeBody body = true ->
  In (Store k t) (sites body) -> exists a s, t = LSymbol a s.
Proof.
  unfold wholeBody. rewrite forallb_forall. intros H I. specialize (H _ I).
  destruct t; try discriminate. eauto.
Qed.
Theorem wholeStorage_process d id p k t : wholeStorage d = true ->
  In (id,p) (process_table d) -> In (Store k t) (sites (process_body p)) ->
  exists a s, t = LSymbol a s.
Proof.
  unfold wholeStorage. rewrite !andb_true_iff. intros [[H _] _] I M.
  apply forallb_forall with (x:=(id,p)) in H; [|exact I].
  exact (wholeBody_store _ _ _ H M).
Qed.
Theorem wholeStorage_continuous d i e c : wholeStorage d = true ->
  In (i,e) (instance_table d) -> In (ContinuousItem c) (instance_items e) ->
  exists a s, continuous_target c = LSymbol a s.
Proof.
  unfold wholeStorage. rewrite andb_true_iff. intros [_ H] I M.
  apply forallb_forall with (x:=(i,e)) in H; [|exact I].
  unfold wholeInstance in H. apply andb_true_iff in H as [_ H].
  apply forallb_forall with (x:=ContinuousItem c) in H; [|exact M].
  cbn [wholeTarget] in H. destruct (continuous_target c); try discriminate. eauto.
Qed.

(* Full-value reduction can get stuck on a missing destination. Only this
   readiness failure is retryable. Bounds, typing and height failures are not
   requests to guess unknown values or grant an additional round budget. *)
Definition resumeMissing {A} (whole : bool) (r : Result A) (resume : unit -> Result A) :=
  match r with Missing => if whole then Missing else resume tt | _ => r end.
Lemma resumeMissing_whole {A} r (resume : unit -> Result A) :
  resumeMissing true r resume = r.
Proof. destruct r; reflexivity. Qed.
