From Stdlib Require Import List.
From Cyclith.Activation.Exec Require Import Operands Statement Address Output Deposit.
From Cyclith.Activation.Spec Require Import Address Statement Operands.
From Cyclith.Activation.Proofs Require Import Operands.
From Cyclith.Runtime Require Import Comb.CombOriginExternal.
Import ListNotations.

Lemma collected_member {A B} (f : A -> Result B) rows values v :
  collect f rows = Done values -> In v values -> exists a, In a rows /\ f a = Done v.
Proof.
  rewrite collect_exact. induction 1; [contradiction|].
  intros [<-|M]; [exists x; split; [now left|assumption]|].
  destruct (IHForall2 M) as [a [I V]]. exists a; split; [now right|assumption].
Qed.

Lemma independent_member {A B} (f : A -> Result B) rows values v :
  finishIndependent (map f rows) = Done values -> In v values ->
  exists a, In a rows /\ f a = Done v.
Proof.
  unfold finishIndependent. destruct (CombSettling.hardErrors (map f rows)) as [|[|[|n]]]; try discriminate.
  intros C M. destruct (collected_member _ _ _ _ C M) as [r [I E]].
  apply in_map_iff in I as [a [<- I]]. now exists a.
Qed.

(* Evidence for a single exported write, with the actual design row and
   execution site. The path always denotes the receiving instance. *)
Inductive WriteOrigin d h (snapshot : HMap) : ScopedWrite -> Prop :=
| FromContinuous path row c shape e a v :
    In (row,c) (continuousItems d) ->
    WFTarget d (InstanceOwner (last path (rootInstance d))) (continuous_target c) shape ->
    resolveTarget d (last path (rootInstance d))
      (expressionRunner d (last path (rootInstance d)) h) e (continuous_target c) = Done a ->
    WriteOrigin d h snapshot (scoped path a v)
| FromOutput path id p l ctx shape e a v :
    In (id,p,OutputValue l ctx) (connections d) ->
    WFTarget d (InstanceOwner (last path (rootInstance d))) l shape ->
    resolveTarget d (last path (rootInstance d))
      (expressionRunner d (last path (rootInstance d)) h) e l = Done a ->
    WriteOrigin d h snapshot (scoped path a v)
| FromInput path j sub id p l v :
    entry d j = Some sub -> instance_parent sub = Some (last path (rootInstance d)) ->
    WFPort d id p -> port_owner p = j -> port_direction p = PortInput ->
    shapeOf d (port_type p) = Some l ->
    WriteOrigin d h snapshot (scoped (path ++ [j]) (RootAt l (InstanceSlot (port_internal p))) v)
| FromProcess path id p node env span batch w :
    In (id,p) (process_table d) -> process_owner p = last path (rootInstance d) ->
    combProcess p = true -> descend path snapshot = Some node ->
    activate d h p (enter node) = Done (FellThrough env,[]) ->
    In span (bodyWrites d false p) -> extractSpan d path env span = Done batch ->
    In w batch -> write_path w = path -> WriteOrigin d h snapshot w.

Lemma span_path d path env span batch w :
  extractSpan d path env span = Done batch -> In w batch -> write_path w = path.
Proof.
  unfold extractSpan. intros E M. apply next_done in E as [decl [_ E]].
  apply next_done in E as [l [_ E]]. destruct (lookup _ _) as [v|].
  2: { injection E as <-. contradiction. }
  destruct (_ && _)%bool.
  - injection E as <-. destruct M as [<-|[]]. reflexivity.
  - destruct (collected_member _ _ _ _ E M) as [piece [_ P]].
    unfold pieceWrite in P. apply next_done in P as [a [_ P]].
    apply next_done in P as [sub [_ P]]. destruct sub; try discriminate. now injection P as <-.
Qed.

Lemma capture_origin d h snapshot path node binding value a v id p :
  In (id,p,binding) (connections d) ->
  (forall l ctx, binding = OutputValue l ctx ->
    exists shape, WFTarget d (InstanceOwner (last path (rootInstance d))) l shape) ->
  captureOutput d (last path (rootInstance d)) (expressionRunner d (last path (rootInstance d)) h)
    (enter node) binding value = Done (Some (a,v)) -> WriteOrigin d h snapshot (scoped path a v).
Proof.
  intros I T C. destruct binding; cbn [captureOutput] in C; try discriminate.
  apply next_done in C as [addr [A C]]. apply next_done in C as [u [_ C]].
  injection C as <- <-. destruct (T _ _ eq_refl) as [shape F]. econstructor 2; eassumption.
Qed.

Lemma external_origin d (V : StaticValid d) clocks boxes h snapshot path j sub ws w :
  entry d j = Some sub -> instance_parent sub = Some (last path (rootInstance d)) ->
  externalDriver d clocks boxes h (last path (rootInstance d)) j path snapshot = Done ws ->
  In w ws -> WriteOrigin d h snapshot w /\ write_path w = path.
Proof.
  intros E P R M. unfold externalDriver in R. apply next_done in R as [r [C R]].
  unfold externalCall in C. apply next_done in C as [box [_ C]].
  destruct (externalInterface _ _ _ _); [|discriminate].
  apply next_done in C as [node [_ C]]. apply next_done in C as [opaque [_ C]].
  rewrite E in C. cbn [require next] in C. apply next_done in C as [inputs [_ C]].
  apply next_done in C as [writes [Rows C]]. injection C as <-. injection R as <-.
  cbn [snd] in M. apply in_concat in M as [batch [B M]].
  destruct (independent_member _ _ _ _ Rows B) as [[id p] [I O]].
  unfold externalOutput in O. apply next_done in O as [q [_ O]]. apply next_done in O as [v [_ O]].
  apply next_done in O as [val [_ O]]. apply next_done in O as [binding [F O]].
  apply next_done in O as [[[a data]|] [A O]]; [|injection O as <-; contradiction].
  apply next_done in O as [after [_ O]]. injection O as <-. destruct M as [<-|[]].
  split; [|reflexivity]. unfold require in F. cbn [fst] in F.
  destruct (bindingFor sub id) eqn:L; [|discriminate]. injection F as ->.
  destruct (external_output_binding_origin d V _ _ _ _ _ _ E P I L) as [_ [_ [_ [_ [K T]]]]].
  eapply capture_origin; eassumption.
Qed.

Theorem driver_origin d (V : StaticValid d) clocks boxes h snapshot dr ws w :
  In dr (enumerateDrivers d clocks (selectedExternal boxes)) ->
  runDriver d h (externalDriver d clocks boxes) dr snapshot = Done ws -> In w ws ->
  WriteOrigin d h snapshot w /\ Forall (fun j => boxes j = None) (write_path w).
Proof.
  intros I R M. pose proof (enumerateDrivers_static_origin d V _ _ _ I) as O.
  assert (P : Forall (fun j => boxes j = None) (driver_path dr)).
  { pose proof (enumerateDrivers_no_opaque_path _ _ _ _ I) as X.
    rewrite Forall_forall in X |- *. intros j J. specialize (X j J).
    unfold selectedExternal in X. now destruct (boxes j). }
  destruct dr as [path body]. cbn [driver_body driver_path] in O,P.
  unfold runDriver in R. cbn [driver_path driver_body] in R. apply next_done in R as [node [N R]].
  unfold require in N. destruct (descend path snapshot) eqn:D; [|discriminate]. injection N as ->.
  destruct body as [owner c|id|owner j id b|owner j id b|owner j]; cbn [StaticDriverOrigin] in O.
  - destruct O as [-> [[row Irow] [[shape F] _]]]. apply next_done in R as [[a v] [C R]].
    injection R as <-. destruct M as [<-|[]]. unfold captureContinuous in C.
    apply next_done in C as [addr [A C]]. apply next_done in C as [val [_ C]].
    apply next_done in C as [mid [_ C]]. injection C as -> ->. split; [econstructor 1; eassumption|exact P].
  - destruct O as [p [Row [Owner Kind]]].
    pose proof (proj2 (lookup_spec process_id_eq_dec _ _ _ (origin_process_unique d V)) Row) as L.
    rewrite L in R. cbn [require next] in R. unfold processEffect in R.
    apply next_done in R as [[[v|env] log] [A R]]; try discriminate.
    destruct log; try discriminate. apply next_done in R as [patches [C R]]. injection R as <-.
    apply in_concat in M as [batch [B M]]. destruct (collected_member _ _ _ _ C B) as [span [S T]].
    apply normalizedSpans_in in S. pose proof (span_path _ _ _ _ _ _ T M) as Path.
    split; [econstructor 4; eassumption|now rewrite Path].
  - destruct O as [-> [X [sub [assoc [p [E [Parent [_ [_ [_ [L [Owner [Dir [F _]]]]]]]]]]]]]].
    rewrite L in R. cbn [require next] in R. apply next_done in R as [l [Shape R]].
    apply next_done in R as [value [_ R]]. apply next_done in R as [v [_ R]].
    injection R as <-. destruct M as [<-|[]]. split.
    + unfold require in Shape. destruct (shapeOf d (port_type p)) eqn:Q; [|discriminate].
      injection Shape as ->. econstructor 3; eassumption.
    + cbn [scoped write_path]. apply Forall_app. split; [assumption|]. constructor; [|constructor].
      unfold selectedExternal in X. now destruct (boxes j).
  - destruct O as [-> [_ [sub [assoc [p [_ [_ [_ [_ [_ [L [_ [_ [_ [_ [K T]]]]]]]]]]]]]]]].
    rewrite L in R. cbn [require next] in R. apply next_done in R as [child [_ R]].
    apply next_done in R as [value [_ R]]. apply next_done in R as [[[a v]|] [A R]];
      [|injection R as <-; contradiction]. apply next_done in R as [mid [_ R]].
    injection R as <-. destruct M as [<-|[]]. split; [eapply capture_origin; eassumption|exact P].
  - destruct O as [-> [_ [e [sub [_ [_ [E Parent]]]]]]].
    destruct (external_origin d V _ _ _ _ _ _ _ _ _ E Parent R M) as [T Path]. now rewrite Path.
Qed.
