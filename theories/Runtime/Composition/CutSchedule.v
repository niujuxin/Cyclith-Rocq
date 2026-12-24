From Stdlib Require Import List Bool.
From Cyclith Require Import IR.IR.
From Cyclith.Activation.Proofs Require Import Operands.
From Cyclith.Runtime Require Export Cycle.CycleUnique Comb.CombSettling Comb.ConcreteComb
  Comb.ExternalComb.
Import ListNotations.

(* A schedule of the open part of a flat design.  At a cut we read all
   actuals before releasing ANY output. The response comes from extracting
   the isolated flat occurrence, never from the imported pure function. *)
Definition boundaryInputs d clocks h parent j x e m :=
  finishIndependent (map (externalInput d parent j h x e (map combPortOf (mtrs_inputs m)))
                         (dataInputs d clocks j)).
Definition release d h parent path x e j outputs ports :=
  take writes <- finishIndependent (map
    (externalOutput d parent h path x e (map combPortOf ports) outputs) (dataOutputs d j));
  Done (List.concat writes).

Definition flatResponse d j path flat :=
  take t <- require (descend (path ++ [j]) flat);
  take ports <- describePorts d (dataOutputs d j);
  take o <- extractOutputs ports t;
  Done (ports,o).

Definition gatedCall rt flat h parent j path snapshot :=
  let d := concrete_design rt in let clocks := concrete_clocks rt in
  take c <- require (concrete_imports rt j);
  take x <- require (descend path snapshot);
  take s <- require (child x j);
  take e <- require (entry d j);
  take args <- boundaryInputs d clocks h parent j x e (imported_mtrs c);
  take po <- flatResponse d j path flat;
  release d h parent path x e j (snd po) (fst po).

Definition cutMask rt := selectedExternal (importedComb (concrete_imports rt)).
Definition visibleDrivers rt :=
  enumerateDrivers (concrete_design rt) (concrete_clocks rt) (cutMask rt).
Definition gatedRound rt flat h := concreteRound (concrete_design rt)
  (concrete_clocks rt) (cutMask rt) (gatedCall rt flat) h.

(* Only arguments actually delivered to a cut are in the assume-guarantee
   domain. A deferred driver, for example, makes no call. *)
Definition CallAt rt h t (P : InstanceId -> CycleImport -> list InstanceId -> HMap -> HMap -> Prop) dr :=
    match driver_body dr with
    | ExternalDriver parent j =>
      match concrete_imports rt j, descend (driver_path dr) t, entry (concrete_design rt) j with
      | Some c, Some x, Some e =>
          match child x j, boundaryInputs (concrete_design rt) (concrete_clocks rt) h
            parent j x e (imported_mtrs c) with
          | Some s, Done args => P j c (driver_path dr) (packInputs args) s
          | _,_ => True end
      | _,_,_ => True end
    | _ => True end.

Definition CallsAt rt h t P := forall dr, In dr (visibleDrivers rt) -> CallAt rt h t P dr.

Lemma calls_list rt h t P : Forall (CallAt rt h t P) (visibleDrivers rt) -> CallsAt rt h t P.
Proof. exact (proj1 (Forall_forall _ _)). Qed.

(* A finite proof tree for a causal schedule. No observations or steps of
   a boxed execution are used as premises. Each barrier is checked against
   the native driver list, including the uncut children. *)
Inductive GatedPath rt flat h P : HMap -> HMap -> Prop :=
| gate_stop t : CallsAt rt h t P ->
    gatedRound rt flat h t = Done (Build_Round t false) -> GatedPath rt flat h P t t
| gate_next a r t : CallsAt rt h a P -> gatedRound rt flat h a = Done r ->
    GatedPath rt flat h P (round_state r) t -> GatedPath rt flat h P a t.

Definition ResponseLaw rt flat h (P : InstanceId -> CycleImport -> list InstanceId -> HMap -> HMap -> Prop) :=
  forall j c path i s, concrete_imports rt j = Some c -> P j c path i s ->
  exists ports o, flatResponse (concrete_design rt) j path flat = Done (ports,o) /\
    forall owner x e,
    release (concrete_design rt) h owner path x e j
      (snd (mtrs_func (imported_mtrs c) i s)) (mtrs_outputs (imported_mtrs c)) =
    release (concrete_design rt) h owner path x e j o ports.

Definition Interfaces rt := forall j c, concrete_imports rt j = Some c ->
  externalInterface (concrete_design rt) (concrete_clocks rt) j
    (combExternalOf (imported_mtrs c)) = true.

Lemma gated_driver rt flat h P t dr : Interfaces rt -> ResponseLaw rt flat h P ->
  CallsAt rt h t P -> In dr (visibleDrivers rt) ->
  runDriver (concrete_design rt) h (externalDriver (concrete_design rt) (concrete_clocks rt)
    (importedComb (concrete_imports rt))) dr t =
  runDriver (concrete_design rt) h (gatedCall rt flat) dr t.
Proof.
  intros Ports Law Calls D. specialize (Calls dr D). unfold CallAt in Calls.
  destruct dr as [path body]. unfold runDriver. cbn [driver_path driver_body] in *.
  destruct body; try reflexivity. destruct (descend path t) as [x|] eqn:X; [|reflexivity].
  cbn [require next]. unfold gatedCall,externalDriver,externalCall,importedComb.
  destruct (concrete_imports rt child) as [c|] eqn:C; [|reflexivity].
  cbn [option_map require next]. rewrite (Ports _ _ C),X.
  cbn [require next]. destruct (HMap.child x child) as [s|] eqn:S; [|reflexivity].
  destruct (entry (concrete_design rt) child) as [e|] eqn:E; [|reflexivity].
  cbn [require next combExternalOf comb_inputs comb_outputs comb_step].
  unfold boundaryInputs in *. destruct (finishIndependent (map (externalInput _ _ _ _ _ _ _) _))
    as [args| | | |] eqn:A; try reflexivity.
  destruct (Law child c path (packInputs args) s C Calls) as [ports [o [F R]]].
  rewrite F. cbn [next fst snd]. rewrite <- R. unfold release.
  destruct (finishIndependent (map (externalOutput _ _ _ _ _ _ _ _) _)); reflexivity.
Qed.

Definition inlineVersion rt :=
  {| concrete_design := concrete_design rt;
     concrete_static_valid := concrete_static_valid rt;
     concrete_clocks := concrete_clocks rt;
     concrete_clock_domain := concrete_clock_domain rt;
     concrete_imports := fun _ => None |}.

Definition observedCut rt j :=
  find (externalOccurrence j) (visibleDrivers rt).

(* This is the call made by [concreteExternal], not a separate edge oracle. *)
Definition Delivered rt h t j c path i s := exists owner x e args,
  concrete_imports rt j = Some c /\
  observedCut rt j = Some (Build_LocatedDriver path (ExternalDriver owner j)) /\
  descend path t = Some x /\ child x j = Some s /\
  entry (concrete_design rt) j = Some e /\
  boundaryInputs (concrete_design rt) (concrete_clocks rt) h owner j x e
    (imported_mtrs c) = Done args /\ i = packInputs args.

Lemma delivered_update rt h t j c path i s : Interfaces rt ->
  Delivered rt h t j c path i s ->
  singleRound (cycleComb rt emptyTree emptyTree) h t = Done (Build_Round t false) ->
  concreteExternal rt h t j = Some (Done (fst (mtrs_func (imported_mtrs c) i s))).
Proof.
  intros Ports [owner [x [e [args [C [F [X [S [E [A ->]]]]]]]]]] Fix.
  pose proof (complete_round_all_done _ _ _ _ Fix) as D.
  pose proof (proj1 (find_some _ _ F)) as M.
  unfold observations in D. apply Forall_forall with (x := runDriver (concrete_design rt) h
    (externalDriver (concrete_design rt) (concrete_clocks rt) (importedComb (concrete_imports rt)))
    (Build_LocatedDriver path (ExternalDriver owner j)) t) in D.
  2: { apply in_map_iff. exists (Build_LocatedDriver path (ExternalDriver owner j)). auto. }
  destruct D as [ws D]. unfold runDriver in D. cbn [driver_path driver_body] in D.
  rewrite X in D. cbn [require next] in D. unfold externalDriver in D.
  apply next_done in D as [[u w] [Call _]].
  unfold concreteExternal. unfold observedCut,visibleDrivers,cutMask in F.
  rewrite F. cbn [driver_path driver_body]. rewrite Call.
  assert (B : importedComb (concrete_imports rt) j = Some (combExternalOf (imported_mtrs c)))
    by (unfold importedComb; now rewrite C).
  rewrite B. unfold externalCall in Call. rewrite B in Call. cbn [require next] in Call.
  rewrite (Ports _ _ C), X in Call. cbn [require next] in Call.
  rewrite S, E in Call. cbn [require next comb_inputs combExternalOf] in Call.
  unfold boundaryInputs in A. rewrite A in Call. cbn [next] in Call.
  apply next_done in Call as [writes [_ Call]]. injection Call as U _. now subst u.
Qed.

Lemma gated_round rt flat h P t i s : Interfaces rt -> ResponseLaw rt flat h P ->
  CallsAt rt h t P -> singleRound (cycleComb rt i s) h t = gatedRound rt flat h t.
Proof.
  intros Ports Law Calls. unfold gatedRound, concreteRound.
  unfold singleRound,observations. cbn [cycleComb typedDesignRuntime concreteRuntime
    runtime_run runtime_drivers]. unfold finishConcreteRound,finishRound.
  f_equal. apply map_ext_in. intros dr D. exact (gated_driver rt flat h P t dr Ports Law Calls D).
Qed.

Theorem replay_gated_path rt flat h P a t i s : Interfaces rt -> ResponseLaw rt flat h P ->
  GatedPath rt flat h P a t ->
  chain (cycleComb rt i s) a t /\ CompleteFixedPoint (cycleComb rt i s) t /\ CallsAt rt h t P.
Proof.
  intros Ports Law Path. induction Path as [t C F|a r t C R Run [Tail Last]].
  - split; [constructor|]. split; [|exact C].
    apply (singleRound_sound _ h). now rewrite (gated_round rt flat h P _ _ _ Ports Law C).
  - split; [|exact Last]. assert (Step : RoundStep (cycleComb rt i s) a r).
    { apply (singleRound_sound _ h). now rewrite (gated_round rt flat h P _ _ _ Ports Law C). }
    clear Run Last. induction Tail; [eapply chain_round; [constructor|exact Step]|].
    eapply chain_round; eauto.
Qed.
