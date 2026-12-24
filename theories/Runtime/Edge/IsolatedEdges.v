From Stdlib Require Import List Sorting.Permutation.
Require Import Cyclith.Check.Check.
From Cyclith.Activation.Exec Require Import HMap Statement.
From Cyclith.Activation.Spec Require Import Storage Operands Statement Trace.
From Cyclith.Activation.Proofs Require Import Statement Locality.
From Cyclith.Runtime Require Import Edge.EdgePhase Edge.EdgeTreeOrder Edge.ActivationOrder
  Trace.DriverRegions Trace.WriteCoverage Trace.BlockingCoverage Edge.ProcessPermutation
  Edge.RegionCommit Edge.NativeDelta Edge.NativeSimulation Edge.ReplayDelta Edge.LocalOrder.
Import ListNotations.

(* Each row is evaluated on the original snapshot, never on a replay prefix.
   A failed row contributes its exact label and no speculative effects. *)
Definition IsolatedRow d h base p (record : Trace * Result Writes) :=
  match runEdgeProcess d h base p with
  | Done (a,ws) => snd record = Done ws /\
      TracedActivation d h p base (FellThrough a) ws (fst record)
  | err => record = ([],take run <- err; Done (snd run))
  end.

Definition IsolatedRuns d h base := Forall2 (IsolatedRow d h base).
Definition replayBlocking (records : list (Trace * Result Writes)) :=
  flat_map (fun r => blockingWrites (fst r)) records.
Definition isolatedCommit base records :=
  take logs <- aggregate (map snd records);
  take after <- commitWrites (freshFrame base) (replayBlocking records);
  commitEdges after logs.

Definition sequentialCommit d h base ps :=
  take runs <- activateEdges d h base ps;
  commitEdges (freshFrame (fst runs)) (snd runs).

Theorem isolated_runs_total d h base ps : exists records, IsolatedRuns d h base ps records.
Proof.
  induction ps as [|p ps [rs IH]]; [exists []; constructor|].
  assert (One : exists r, IsolatedRow d h base p r).
  { unfold IsolatedRow. destruct (runEdgeProcess d h base p) as [[a ws]| | | |] eqn:H;
      try (eexists; reflexivity).
    destruct (activation_traced _ _ _ _ _ _ H) as [events T].
    exists (events,Done ws). now split. }
  destruct One as [r R]. exists (r::rs). now constructor.
Qed.

Lemma delta_append d owner X Y e f g : Delta d owner X e f -> Delta d owner Y f g ->
  Delta d owner (X ++ Y) e g.
Proof.
  intros [E [_ [A B]]] [_ [G [C D]]]. split; [exact E|]. split; [exact G|]. split.
  - intros a i N. destruct (option_eq_dec Bool.bool_dec (readLane (freshFrame e) a i)
      (readLane (freshFrame f) a i)) as [Eq|Ne].
    + rewrite Eq in N. destruct (C _ _ N) as [s [I L]]. exists s. rewrite in_app_iff. tauto.
    + destruct (A _ _ Ne) as [s [I L]]. exists s. rewrite in_app_iff. tauto.
  - intros s N a i n K L.
    assert (Dec : (lookup e (InstanceSlot s) = None <-> lookup f (InstanceSlot s) = None) \/
      ~ (lookup e (InstanceSlot s) = None <-> lookup f (InstanceSlot s) = None)).
    { destruct (lookup e _), (lookup f _); intuition discriminate. }
    destruct Dec as [Eq|Ne].
    + destruct (D s ltac:(tauto) a i n K L) as [x [I P]]. exists x. rewrite in_app_iff. tauto.
    + destruct (B s Ne a i n K L) as [x [I P]]. exists x. rewrite in_app_iff. tauto.
Qed.

Lemma commitEdges_equiv e f logs : EnvEquiv e f ->
  match commitEdges e logs, commitEdges f logs with
  | Done x, Done y => EnvEquiv x y
  | x,y => failure x = failure y end.
Proof.
  intro Q. unfold commitEdges.
  destruct (commitProcesses_respects_equiv (fun _ => True) (fun _ => True)
    (fun _ _ _ _ _ _ => I) (fun e f ws _ _ _ => process_equiv e f ws)
    e f logs I I ltac:(apply Forall_forall; auto) Q) as [V T].
  destruct (commitProcesses e logs), (commitProcesses f logs). cbn [fst snd] in V,T.
  rewrite T. destruct (aggregate l0); cbn [next]; auto.
Qed.

Section Isolation.
Context (d : TypedDesign) (owner : InstanceId) (h : nat) (valid : StaticValid d).

Definition Away X (rows : list (ProcessId * Process)) := forall r, In r rows ->
  Disjoint X (bodyReads d (snd r)) /\ Disjoint X (bodyWrites d false (snd r)).

Lemma isolated_step id p X base current record :
  In (id,p) (process_table d) -> process_owner p = owner -> Delta d owner X base current ->
  Disjoint X (bodyReads d p) -> Disjoint X (bodyWrites d false p) ->
  IsolatedRow d h base p record ->
  activationTag d h current p = snd record /\
  Delta d owner (X ++ bodyWrites d true p) base (activationNext d h current p) /\
  exists b, commitWrites (freshFrame current) (blockingWrites (fst record)) = Done b /\
    EnvEquiv (freshFrame (activationNext d h current p)) b.
Proof.
  intros M O D Read Write Row. pose proof (proj1 valid) as W.
  pose proof (runEdgeProcess_simulation d owner h p X base current W
    (ex_intro _ id M) O D Read Write) as S.
  unfold IsolatedRow in Row. unfold activationTag, activationNext.
  destruct (runEdgeProcess d h base p) as [[a ws]| | | |] eqn:A;
    destruct (runEdgeProcess d h current p) as [[g vs]| | | |] eqn:G;
    cbn [failure] in S; try (destruct S; congruence).
  2-5: subst record; split; [reflexivity|]; split;
    [eapply delta_append; [exact D|apply delta_refl; exact (proj1 (proj2 D))]|
     exists (freshFrame current); split; [reflexivity|intro; reflexivity]].
  destruct S as [<- View]. destruct Row as [Tag T]. split; [exact (eq_sym Tag)|].
  pose proof (proj1 (proj2 D)) as Fits.
  pose proof (runEdgeProcess_delta d h current p g ws owner W (ex_intro _ id M) O Fits G) as Step.
  split; [exact (delta_append _ _ _ _ _ _ _ D Step)|].
  destruct (activation_write_footprints _ _ _ _ _ _ _ _ W M T) as [C [_ [Replay _]]].
  pose proof (proj1 (traced_blocking_covered d W _ _ _ _ _ _ (wf_process_stmt _ _ _ W M) T)) as L.
  rewrite O in L. assert (Apart : Disjoint X (bodyWrites d true p)).
  { intros x y I J. apply (Write x y I). now apply blocking_writes_in_all. }
  destruct (commit_delta_replay d owner _ _ _ _ _ _ W D Apart L C Replay) as [b [B V]].
  exists (freshFrame b). split; [exact B|].
  exact (delta_diamond d owner X (bodyWrites d true p) current a g b W Apart View V Step
    (commitWrites_delta d owner _ _ _ _ W L C Fits B)).
Qed.

Theorem isolated_replay rows records X base current :
  ActivationRows d owner rows -> Away X rows -> Delta d owner X base current ->
  IsolatedRuns d h base (map snd rows) records ->
  snd (rowRuns d h current rows) = map snd records /\
  exists b, commitWrites (freshFrame current) (replayBlocking records) = Done b /\
    EnvEquiv (freshFrame (fst (rowRuns d h current rows))) b.
Proof.
  revert records X current. induction rows as [|[id p] rows IH]; intros records X current [N F] Sep D Runs.
  - inversion Runs; subst. split; [reflexivity|]. exists (freshFrame current).
    split; [reflexivity|intro; reflexivity].
  - inversion Runs as [|? r ? rs One More]; subst. inversion N as [|? ? Fresh Keys]; subst.
    apply Forall_cons_iff in F. destruct F as [[E O] Rest].
    destruct (Sep (id,p) (or_introl eq_refl)) as [Read Write].
    pose proof E as M. apply filter_In in M. destruct M as [M _].
    destruct (isolated_step id p X base current r M O D Read Write One) as [Tag [Next [b [B V]]]].
    assert (Later : Away (X ++ bodyWrites d true p) rows).
    { intros s I. destruct (Sep s (or_intror I)) as [A C].
      rewrite Forall_forall in Rest. destruct (Rest s I) as [S _].
      assert (Distinct : fst (id,p) <> fst s).
      { intro Eq. apply Fresh. cbn [fst] in Eq. rewrite Eq. now apply in_map. }
      destruct (row_separation d valid (id,p) s E S Distinct) as [P Q].
      split; intros x y J K; apply in_app_or in J; destruct J as [J|J];
        [exact (A x y J K)|exact (P x y J K)|exact (C x y J K)|exact (Q x y J K)]. }
    destruct (IH rs _ _ (conj Keys Rest) Later Next More) as [Tags [last [B' V']]].
    rewrite rowRuns_cons. cbn [fst snd map]. split; [now rewrite Tag,Tags|].
    destruct (commit_equiv _ _ _ _ V B') as [other [C Q]]. exists other. split.
    + unfold replayBlocking. cbn [flat_map]. rewrite commit_append,B. exact C.
    + intro k. rewrite V'. apply Q.
Qed.

Theorem isolated_rows_equivalent rows records base :
  ActivationRows d owner rows -> EnvFits d owner (freshFrame base) ->
  IsolatedRuns d h base (map snd rows) records ->
  match sequentialCommit d h base (map snd rows), isolatedCommit base records with
  | Done x, Done y => EnvEquiv x y
  | x,y => failure x = failure y end.
Proof.
  intros R F Runs. assert (Empty : Away [] rows) by (intros r _; split; intros x y I; inversion I).
  destruct (isolated_replay rows records [] base base R Empty (delta_refl _ _ _ _ F) Runs)
    as [Tags [b [B E]]].
  rewrite rowRuns_native in Tags,E. unfold sequentialCommit, activateEdges, isolatedCommit.
  destruct (activateProcesses d h base (map snd rows)) as [a labels]. cbn [fst snd] in Tags,E.
  rewrite Tags,B. destruct (aggregate (map snd records)); cbn [next fst snd]; try reflexivity.
  now apply commitEdges_equiv.
Qed.

Theorem sequential_isolated_equivalent snapshot ps records :
  EnvFits d owner (enter snapshot) -> Permutation (localEdges d owner) ps ->
  IsolatedRuns d h (enter snapshot) ps records ->
  match edgeLocalStateOrder d h snapshot ps, isolatedCommit (enter snapshot) records with
  | Done x, Done y => EnvEquiv x y
  | x,y => failure x = failure y end.
Proof.
  intros F P. destruct (localEdges_permutation_rows d owner ps P) as [rows [-> [R _]]].
  exact (isolated_rows_equivalent rows records (enter snapshot)
    (activation_rows_permutation d owner _ _ R (local_activation_rows d owner valid)) F).
Qed.
End Isolation.
