From Stdlib Require Import List.
Require Import Cyclith.Check.Check.
From Cyclith.Activation.Exec Require Import HMap Operands Eval Address Deposit Statement.
From Cyclith.Activation.Spec Require Import Storage Operands Statement.
From Cyclith.Runtime Require Import Edge.EdgePhase Trace.DriverRegions Edge.ActivationOrder
  Trace.StoreView Trace.StatementView Trace.TraceSites Trace.WriteCoverage Trace.ValueShapes
  Trace.ValueProjection Trace.EnvViews Trace.ExpressionInduction Edge.ReplayDelta Trace.ReadPresence
  Trace.ObserveTyping.
Import ListNotations.

Lemma typed_projection d X : TypedSelectProjection d X.
Proof.
  intros a t sel extra w v u Static Fit [P [B C]].
  exact (select_projection valueLanes_length
    (fun l x y F G => proj1 (fits_same_shape l x y F G))
    (fun l x y F G => proj2 (fits_same_shape l x y F G))
    d X a t sel extra w v u Static Fit P B C).
Qed.

Lemma window_compatible d owner h e t sel w : WF d ->
  runWindow d owner (statementBody (runStmt d owner h)) e sel = Done w ->
  StaticWindowCompatible d t sel w.
Proof.
  intros W E region. destruct (shapeOf d t); cbn [require next]; [|discriminate].
  destruct (runWindow _ _ _ emptyEnv _) eqn:S; cbn [next]; try discriminate.
  now rewrite (wf_static_windows d W owner h e sel _ _ S E).
Qed.

Lemma view_locals_update d owner X e f (update : ValueMap -> ValueMap) : R d owner X e f ->
  R d owner X (Build_Env (own e) (update (locals e))) (Build_Env (own f) (update (locals f))).
Proof.
  intros [L E F D P]. constructor; [cbn; now rewrite L|exact E|exact F| |exact P].
  intros key bit s K. specialize (D key bit s K). unfold readLane,readLeaf in *.
  rewrite K in D |- *. exact D.
Qed.

Lemma resolved_store_view d owner X p l layout h e f a v : WF d ->
  In (Store Blocking l) (sites (process_body p)) -> WFTarget d (InstanceOwner owner) l layout ->
  Disjoint X (bodyWrites d false p) -> R d owner X e f ->
  resolveTarget d owner (statementBody (runStmt d owner h)) e l = Done a ->
  ViewResult (R d owner X) (store e a v) (store f a v).
Proof.
  intros W S L D V T. eapply (store_simulation d owner X (bodyWrites d false p) e f a v
    (proj1 (proj1 W)) V); [|exact D|].
  - destruct a as [z [i|i]| |]; try exact I. exact (resolved_root_layout d W _ _ _ _ _ _ _ L T).
  - intros key bit s K A.
    destruct (resolved_target_covered d W (wf_static_windows d W) owner h e _ _ _ _ _ _ L T A)
      as [[i [decl [Bad _]]]|[span [I Hit]]]; [congruence|].
    exists span. split; [eapply body_writes_site; [exact S|discriminate|exact I]|exact Hit].
Qed.

Section Simulation.
Context (d : TypedDesign) (W : WF d) (owner : InstanceId) (p : Process) (X : list Span).
Context (readable : forall e f i, R d owner X e f ->
  (exists s, In s (bodyReads d p) /\ storage s = i) ->
  (lookup e (InstanceSlot i) = None <-> lookup f (InstanceSlot i) = None)).

Lemma process_read_view e f : R d owner X e f -> forall i t l,
  (exists s, In s (bodyReads d p) /\ storage s = i) -> shapeOf d t = Some l ->
  ResultView (ViewPair X (Focus (Some (whole d i t)) false []))
    (runRead d owner e i l) (runRead d owner f i l).
Proof.
  intros V i t l I S. destruct (view_to_delta _ _ _ _ _ V) as [E [F [D _]]].
  exact (runRead_env_view valueLanes_length
    (fun z x y A B => proj1 (fits_same_shape z x y A B))
    (fun z x y A B => proj2 (fits_same_shape z x y A B)) d owner e f X i t l
    W E F (view_locals _ _ _ _ _ V) D (readable e f i V I) S).
Qed.

Theorem process_body_view h e f :
  WFStmt d (InstanceOwner owner) (process_scope p) (process_body p) ->
  Disjoint X (bodyReads d p) -> Disjoint X (bodyWrites d false p) -> R d owner X e f ->
  ViewResult (ViewOutput (R d owner X))
    (runStmt d owner h (process_body p) e) (runStmt d owner h (process_body p) f).
Proof.
  intros F A B V. eapply (statement_view d owner (sites (process_body p)) (R d owner X));
    [| | | | |exact F|apply incl_refl|exact V].
  - intros x Site n u v U. apply (runExpr_view_equal d owner _ u v X (bodyReads d p)
      value_extensionality A (typed_projection d X) (member_projection d X)
      (fun t s w => window_compatible d owner n u t s w W) (process_read_view _ _ U)).
    intros span I. apply in_flat_map. exists (Observe x). auto.
  - intros kind l Site z T n u v U. apply (resolveTarget_view_equal d owner _ u v X (bodyReads d p)
      value_extensionality A (typed_projection d X) (member_projection d X)
      (fun t s w => window_compatible d owner n u t s w W) (process_read_view _ _ U)
      l (WFTarget_TargetSupported _ _ _ _ T)).
    intros span I. apply in_flat_map. exists (Store kind l). auto.
  - intros u v i x U. exact (view_locals_update d owner X u v (fun m => locals (bind (Build_Env (own u) m) (LocalSlot i) x)) U).
  - intros u v i U. exact (view_locals_update d owner X u v (fun m => locals (forgetLocal (Build_Env (own u) m) i)) U).
  - intros l z S T n u v a x. exact (resolved_store_view d owner X p l z n u v a x W S T B).
Qed.
End Simulation.

(* The only difference allowed on entry is due to prior processes' blocking
   regions. The process's observations, dynamic indices and NBA captures are
   identical. Its own blocking effects preserve the same difference bound. *)
Theorem runEdgeProcess_simulation d owner h p X e f : WF d ->
  (exists id, In (id,p) (process_table d)) -> process_owner p = owner ->
  Delta d owner X e f -> Disjoint X (bodyReads d p) -> Disjoint X (bodyWrites d false p) ->
  match runEdgeProcess d h e p, runEdgeProcess d h f p with
  | Done (a,ws), Done (b,vs) => ws = vs /\ Delta d owner X a b
  | a,b => failure a = failure b /\ failure a <> None end.
Proof.
  intros W [id M] O D Read Write. subst owner. pose proof (wf_process_stmt _ _ _ W M) as F.
  assert (Observed : forall u v i, R d (process_owner p) X u v ->
    (exists s, In s (bodyReads d p) /\ storage s = i) ->
    (lookup u (InstanceSlot i) = None <-> lookup v (InstanceSlot i) = None)).
  { intros u v i V [s [I Eq]].
    exact (observed_slot_presence_agree d _ _ p X u v s i W F
      (fun x => wf_observe_site _ _ _ _ x F) I Eq Read
      (proj2 (proj2 (proj2 (view_to_delta _ _ _ _ _ V))) i)). }
  pose proof (process_body_view d W _ p X Observed h _ _ F Read Write
    (delta_to_view _ _ _ _ _ D)) as A.
  unfold runEdgeProcess,activate.
  destruct (runStmt _ _ _ _ (freshFrame e)) as [[[x|a] ws]| | | |];
    destruct (runStmt _ _ _ _ (freshFrame f)) as [[[y|b] vs]| | | |];
    cbn [ViewResult ViewOutput ViewExit fst snd next failure] in *;
    try contradiction; try (split; [reflexivity|discriminate]);
    destruct A as [V Eq]; try contradiction.
  split; [exact Eq|now apply view_to_delta].
Qed.
