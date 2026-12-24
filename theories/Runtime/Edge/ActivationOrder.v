From Stdlib Require Import List Sorting.Permutation.
Require Import Cyclith.Runtime.Edge.ProcessPermutation.
Require Import Cyclith.Runtime.Trace.LaneExt.
Require Import Cyclith.Check.Check.
Require Import Cyclith.Runtime.Edge.EdgePhase.
Require Import Cyclith.Runtime.Trace.DriverRegions.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Exec.Statement.
Require Import Cyclith.Activation.Spec.Storage.
Require Import Cyclith.Activation.Spec.Statement.
Require Import Cyclith.Runtime.Core.Result.
Import ListNotations.

(* Presence changes protect every declaration-coordinate lane, not merely a
   witness lane. This matters for initially absent aggregate bindings. *)
Definition Delta d owner (X : list Span) (e f : Env) :=
  EnvFits d owner (freshFrame e) /\ EnvFits d owner (freshFrame f) /\
  (forall a i, readLane (freshFrame e) a i <> readLane (freshFrame f) a i ->
    exists x, In x X /\ SpanLane d x a i) /\
  (forall sym, ~ (lookup e (InstanceSlot sym) = None <->
                   lookup f (InstanceSlot sym) = None) ->
    forall a i n, slot a = InstanceSlot sym -> laneCoordinate d a i = Some n ->
      exists x, In x X /\ SpanLane d x a i).

Lemma delta_refl d owner X e : EnvFits d owner (freshFrame e) -> Delta d owner X e e.
Proof.
  intro F. split; [exact F|]. split; [exact F|]. split.
  - intros a i N. contradiction.
  - intros s N. exfalso. apply N. tauto.
Qed.

Lemma delta_lane_outside d owner X e f a i : Delta d owner X e f ->
  (forall x, In x X -> ~ SpanLane d x a i) ->
  readLane (freshFrame e) a i = readLane (freshFrame f) a i.
Proof.
  intros [_ [_ [D _]]] O.
  destruct (option_eq_dec Bool.bool_dec (readLane (freshFrame e) a i)
    (readLane (freshFrame f) a i)) as [E|N]; [exact E|].
  exfalso. destruct (D _ _ N) as [x [I L]]. exact (O x I L).
Qed.

Lemma delta_diamond d owner A B ea eb eab eba : WF d -> Disjoint A B ->
  Delta d owner A eb eab -> Delta d owner A eb eba ->
  Delta d owner B ea eab -> Delta d owner B ea eba ->
  EnvEquiv (freshFrame eab) (freshFrame eba).
Proof.
  intros W D A1 A2 B1 B2. eapply env_lane_ext; [exact W|exact (proj1 (proj2 A1))|
    exact (proj1 (proj2 A2))|]. intros a i.
  destruct (option_eq_dec Bool.bool_dec (readLane (freshFrame eb) a i)
    (readLane (freshFrame eab) a i)) as [Eq|Ne].
  - destruct (option_eq_dec Bool.bool_dec (readLane (freshFrame eb) a i)
      (readLane (freshFrame eba) a i)) as [Eq'|Ne']; [congruence|].
    destruct (proj1 (proj2 (proj2 A2)) _ _ Ne') as [x [X L]].
    assert (O : forall y, In y B -> ~ SpanLane d y a i).
    { intros y Y K. exact (D x y X Y (span_lane_overlap d x y a i L K)). }
    rewrite <- (delta_lane_outside _ _ _ _ _ _ _ B1 O).
    exact (delta_lane_outside _ _ _ _ _ _ _ B2 O).
  - destruct (proj1 (proj2 (proj2 A1)) _ _ Ne) as [x [X L]].
    assert (O : forall y, In y B -> ~ SpanLane d y a i).
    { intros y Y K. exact (D x y X Y (span_lane_overlap d x y a i L K)). }
    rewrite <- (delta_lane_outside _ _ _ _ _ _ _ B1 O).
    exact (delta_lane_outside _ _ _ _ _ _ _ B2 O).
Qed.

Lemma blocking_writes_in_all d p : incl (bodyWrites d true p) (bodyWrites d false p).
Proof.
  intros x X. unfold bodyWrites in *. apply in_flat_map in X.
  destruct X as [s [S X]]. apply in_flat_map. exists s. split; [exact S|].
  destruct s as [v|k l]; [contradiction|]. destruct k; cbn in *; auto; contradiction.
Qed.

Definition ActivationRows d owner (rows : list (ProcessId * Process)) :=
  NoDup (map fst rows) /\
  Forall (fun r => In r (edgeRows d) /\ process_owner (snd r) = owner) rows.

Lemma activation_aggregate_inv {A} (rs : list (Result A)) xs :
  aggregate rs = Done xs -> rs = map Done xs.
Proof.
  revert xs. induction rs as [|r rs IH]; intros xs H; cbn [aggregate] in H.
  - now injection H as <-.
  - destruct r; destruct (aggregate rs) eqn:T; cbn in H; try discriminate.
    injection H as <-. cbn. now rewrite (IH _ eq_refl).
Qed.

Lemma activation_aggregate_permutation {A} (rs ss : list (Result A)) xs ys :
  Permutation rs ss -> aggregate rs = Done xs -> aggregate ss = Done ys ->
  Permutation xs ys.
Proof.
  intros P R S. apply activation_aggregate_inv in R,S. subst rs ss.
  assert (Unwrap : forall zs : list A,
    flat_map (fun r : Result A => match r with Done x => [x] | _ => [] end)
      (map Done zs) = zs).
  { intro zs. induction zs; cbn; congruence. }
  pose proof (Permutation_flat_map (fun r : Result A =>
    match r with Done x => [x] | _ => [] end) P) as Q.
  now rewrite !Unwrap in Q.
Qed.

Section Native.
  Context (d : TypedDesign) (owner : InstanceId) (height : nat).
  Context (valid : StaticValid d).
  Context (native_delta : forall p e after ws,
    (exists id, In (id,p) (process_table d)) ->
    process_owner p = owner -> EnvFits d owner (freshFrame e) ->
    runEdgeProcess d height e p = Done (after,ws) ->
    Delta d owner (bodyWrites d true p) e after).
  Context (native_simulation : forall p X e f,
    (exists id, In (id,p) (process_table d)) ->
    process_owner p = owner -> Delta d owner X e f ->
    Disjoint X (bodyReads d p) -> Disjoint X (bodyWrites d false p) ->
    match runEdgeProcess d height e p, runEdgeProcess d height f p with
    | Done (a,ws), Done (b,vs) => ws = vs /\ Delta d owner X a b
    | a,b => failure a = failure b /\ failure a <> None
    end).

  Definition activationNext e p :=
    match runEdgeProcess d height e p with Done (a,_) => a | _ => e end.
  Definition activationTag e p :=
    take run <- runEdgeProcess d height e p; Done (snd run).
  Definition FrameEquiv e f := EnvEquiv (freshFrame e) (freshFrame f).
  Definition FrameFits e := EnvFits d owner (freshFrame e).

  Lemma edge_row_member r : In r (edgeRows d) ->
    exists id, In (id,snd r) (process_table d).
  Proof.
    intro R. apply filter_In in R. exists (fst r).
    destruct r; exact (proj1 R).
  Qed.

  Lemma activation_next_fits e p :
    (exists id, In (id,p) (process_table d)) ->
    process_owner p = owner -> FrameFits e ->
    FrameFits (activationNext e p).
  Proof.
    intros M O F. unfold activationNext.
    destruct (runEdgeProcess d height e p) as [[a ws]| | | |] eqn:R; auto.
    exact (proj1 (proj2 (native_delta p e a ws M O F R))).
  Qed.

  Lemma frame_delta_empty e f : FrameFits e -> FrameFits f -> FrameEquiv e f ->
    Delta d owner [] e f.
  Proof.
    intros E F Q. split; [exact E|]. split; [exact F|]. split.
    - intros a i N. exfalso. apply N. unfold readLane, readLeaf. now rewrite Q.
    - intros s N. exfalso. apply N.
      specialize (Q (InstanceSlot s)). change (lookup e (InstanceSlot s) = lookup f (InstanceSlot s)) in Q.
      now rewrite Q.
  Qed.

  Lemma activation_respects e f p :
    (exists id, In (id,p) (process_table d)) -> process_owner p = owner ->
    FrameFits e -> FrameFits f -> FrameEquiv e f ->
    activationTag e p = activationTag f p /\
    FrameEquiv (activationNext e p) (activationNext f p).
  Proof.
    intros M O E F Q. pose proof (native_simulation p [] e f M O
      (frame_delta_empty e f E F Q) ltac:(intros x y H; inversion H)
      ltac:(intros x y H; inversion H)) as S.
    unfold activationTag, activationNext.
    destruct (runEdgeProcess d height e p) as [[a ws]| | | |];
      destruct (runEdgeProcess d height f p) as [[b vs]| | | |];
      cbn [failure next snd] in *; try (intuition congruence).
    destruct S as [-> D]. split; [reflexivity|].
    eapply env_lane_ext; [exact (proj1 valid)|exact (proj1 D)|exact (proj1 (proj2 D))|].
    intros a0 i. apply (delta_lane_outside d owner [] a b a0 i D). intros x H; inversion H.
  Qed.

  Lemma row_separation r s : In r (edgeRows d) -> In s (edgeRows d) ->
    fst r <> fst s ->
    Disjoint (bodyWrites d true (snd r)) (bodyReads d (snd s)) /\
    Disjoint (bodyWrites d true (snd r)) (bodyWrites d false (snd s)).
  Proof.
    intros R S N. destruct valid as [W [P [Y [C [D [Race A]]]]]]. split.
    - intros x y X Y0. eapply Race; [| |exact N|apply Direct; exact X|exact Y0].
      + unfold blockers. apply in_map_iff. exists r. auto.
      + unfold observers. apply in_map_iff. exists s. auto.
    - intros x y X Y0. eapply (D (ProcRow (fst r)) (ProcRow (fst s))
        (bodyWrites d false (snd r)) (bodyWrites d false (snd s))).
      + unfold drivers. apply in_or_app. left. apply in_map_iff. exists r.
        split; [reflexivity|]. apply filter_In in R. tauto.
      + unfold drivers. apply in_or_app. left. apply in_map_iff. exists s.
        split; [reflexivity|]. apply filter_In in S. tauto.
      + congruence.
      + now apply blocking_writes_in_all.
      + exact Y0.
  Qed.
  Lemma activation_swap e r s : FrameFits e ->
    In r (edgeRows d) -> In s (edgeRows d) -> fst r <> fst s ->
    process_owner (snd r) = owner -> process_owner (snd s) = owner ->
    activationTag e (snd r) = activationTag (activationNext e (snd s)) (snd r) /\
    activationTag (activationNext e (snd r)) (snd s) = activationTag e (snd s) /\
    FrameEquiv (activationNext (activationNext e (snd r)) (snd s))
      (activationNext (activationNext e (snd s)) (snd r)).
  Proof.
    intros F R S N O P.
    pose proof (edge_row_member r R) as MR.
    pose proof (edge_row_member s S) as MS.
    destruct (row_separation r s R S N) as [RS RW].
    destruct (row_separation s r S R ltac:(congruence)) as [SR SW].
    unfold activationTag, activationNext.
    destruct (runEdgeProcess d height e (snd r)) as [[a wa]| | | |] eqn:A;
      destruct (runEdgeProcess d height e (snd s)) as [[b wb]| | | |] eqn:B.
    all: try (pose proof (native_delta _ _ _ _ MR O F A) as DA;
      pose proof (native_simulation _ _ _ _ MS P DA RS RW) as SA; rewrite B in SA).
    all: try (pose proof (native_delta _ _ _ _ MS P F B) as DB;
      pose proof (native_simulation _ _ _ _ MR O DB SR SW) as SB; rewrite A in SB).
    all: rewrite ?A, ?B.
    all: try (let T := type of SA in match T with
      | context[runEdgeProcess ?dd ?hh ?mid ?pr] =>
        destruct (runEdgeProcess dd hh mid pr) as [[ab wab]| | | |] eqn:AB
      end).
    all: try (let T := type of SB in match T with
      | context[runEdgeProcess ?dd ?hh ?mid ?pr] =>
        destruct (runEdgeProcess dd hh mid pr) as [[ba wba]| | | |] eqn:BA
      end).
    all: cbn [failure next snd] in *; try (intuition congruence).
    destruct SA as [<- DBA]. destruct SB as [<- DAB].
    split; [reflexivity|]. split; [reflexivity|].
    eapply (delta_diamond d owner (bodyWrites d true (snd r))
      (bodyWrites d true (snd s)) a b ab ba).
    - exact (proj1 valid).
    - intros x y X Y. apply (RW x y X). now apply blocking_writes_in_all.
    - exact DBA.
    - exact (native_delta _ _ _ _ MR O (proj1 (proj2 DB)) BA).
    - exact (native_delta _ _ _ _ MS P (proj1 (proj2 DA)) AB).
    - exact DAB.
  Qed.

  Definition rowStep (r : ProcessId * Process) e := runEdgeProcess d height e (snd r).
  Definition rowRuns e rows := executeProcesses rowStep e rows.

  Lemma rowRuns_cons e r rows : rowRuns e (r :: rows) =
    (fst (rowRuns (activationNext e (snd r)) rows),
     activationTag e (snd r) :: snd (rowRuns (activationNext e (snd r)) rows)).
  Proof.
    unfold rowRuns, rowStep, activationNext, activationTag. cbn [executeProcesses].
    destruct (runEdgeProcess d height e (snd r)) as [[a w]| | | |];
      destruct (executeProcesses _ _ rows); reflexivity.
  Qed.

  Lemma rowRuns_respects rows e f :
    Forall (fun r => In r (edgeRows d) /\ process_owner (snd r) = owner) rows ->
    FrameFits e -> FrameFits f -> FrameEquiv e f ->
    FrameEquiv (fst (rowRuns e rows)) (fst (rowRuns f rows)) /\
    snd (rowRuns e rows) = snd (rowRuns f rows).
  Proof.
    intro H. revert e f. induction H as [|r rows [R O] H IH]; intros e f E F Q.
    - split; [exact Q|reflexivity].
    - rewrite !rowRuns_cons. cbn [fst snd].
      destruct (activation_respects e f (snd r) (edge_row_member r R) O E F Q) as [T U].
      destruct (IH _ _ (activation_next_fits _ _ (edge_row_member r R) O E)
        (activation_next_fits _ _ (edge_row_member r R) O F) U) as [V W]. split; [exact V|now rewrite T,W].
  Qed.

  Lemma activation_rows_permutation rows rows' : Permutation rows rows' ->
    ActivationRows d owner rows -> ActivationRows d owner rows'.
  Proof.
    intros P [N F]. split.
    - eapply Permutation_NoDup; [apply Permutation_map; exact P|exact N].
    - eapply Permutation_Forall; eassumption.
  Qed.

  Theorem rowRuns_permutation rows rows' e : Permutation rows rows' ->
    ActivationRows d owner rows -> FrameFits e ->
    FrameEquiv (fst (rowRuns e rows)) (fst (rowRuns e rows')) /\
    Permutation (snd (rowRuns e rows)) (snd (rowRuns e rows')).
  Proof.
    intro P. revert e. induction P as [|r xs ys P IH|r s rows|xs ys zs P IH Q JH];
      intros e H F.
    - split; [intros k; reflexivity|constructor].
    - destruct H as [N V]. inversion N; subst. inversion V as [|? ? [R O] T]; subst.
      rewrite !rowRuns_cons. cbn [fst snd].
      destruct (IH _ ltac:(split; assumption)
        (activation_next_fits _ _ (edge_row_member r R) O F)) as [E L].
      split; [exact E|now constructor].
    - destruct H as [N V]. inversion N as [|? ? Not N']; subst.
      inversion N'; subst. inversion V as [|? ? [R O] T]; subst.
      inversion T as [|? ? [S U] Tail]; subst.
      assert (Ne : fst r <> fst s) by (intro Eq; apply Not; cbn; auto).
      destruct (activation_swap e s r F R S ltac:(congruence) O U) as [A [B E]].
      destruct (rowRuns_respects rows _ _ Tail
        (activation_next_fits _ _ (edge_row_member r S) U
          (activation_next_fits _ _ (edge_row_member s R) O F))
        (activation_next_fits _ _ (edge_row_member s R) O
          (activation_next_fits _ _ (edge_row_member r S) U F)) E) as [J K].
      rewrite !rowRuns_cons. cbn [fst snd]. split; [exact J|].
      rewrite <- A, B, K. apply perm_swap.
    - destruct (IH e H F) as [E L].
      destruct (JH e (activation_rows_permutation _ _ P H) F) as [J K]. split.
      + intros k. transitivity (lookup (freshFrame (fst (rowRuns e ys))) k); auto.
      + now transitivity (snd (rowRuns e ys)).
  Qed.

  Lemma rowRuns_native e rows : rowRuns e rows = activateProcesses d height e (map snd rows).
  Proof.
    revert e. induction rows as [|r rows IH]; intro e; [reflexivity|].
    unfold rowRuns, activateProcesses in *. cbn [map executeProcesses]. unfold rowStep.
    destruct (runEdgeProcess d height e (snd r)) as [[a w]| | | |];
      rewrite IH; reflexivity.
  Qed.

  Theorem activateEdges_failure_permutation rows rows' e :
    ActivationRows d owner rows -> FrameFits e -> Permutation rows rows' ->
    failure (activateEdges d height e (map snd rows)) =
    failure (activateEdges d height e (map snd rows')).
  Proof.
    intros H F P. rewrite !activateEdges_failure, <- !rowRuns_native.
    rewrite <- !aggregate_failure. apply aggregate_error_permutation.
    exact (proj2 (rowRuns_permutation rows rows' e P H F)).
  Qed.

  Theorem activateEdges_success_permutation rows rows' e after logs :
    ActivationRows d owner rows -> FrameFits e -> Permutation rows rows' ->
    activateEdges d height e (map snd rows) = Done (after,logs) ->
    exists after' logs', activateEdges d height e (map snd rows') = Done (after',logs') /\
      FrameEquiv after after' /\ Permutation logs logs'.
  Proof.
    intros H F P Run.
    pose proof (activateEdges_failure_permutation rows rows' e H F P) as Fail.
    destruct (rowRuns_permutation rows rows' e P H F) as [E L].
    rewrite !rowRuns_native in E,L.
    unfold activateEdges in *. destruct (activateProcesses d height e (map snd rows)) as [a ls].
    destruct (activateProcesses d height e (map snd rows')) as [b ms]. cbn in *.
    destruct (aggregate ls) eqn:A; cbn in Run; try discriminate.
    injection Run as <- <-. cbn [next failure] in Fail.
    destruct (aggregate ms) eqn:B; cbn [next failure] in Fail; try discriminate.
    exists b,l0. split; [reflexivity|]. split; [exact E|].
    eapply activation_aggregate_permutation; eauto.
  Qed.

  Context (Good : Writes -> Prop).
  Context (native_log : forall p e after ws,
    (exists id, In (id,p) (process_table d)) ->
    process_owner p = owner -> FrameFits e ->
    runEdgeProcess d height e p = Done (after,ws) ->
    LogCovered d (bodyWrites d false p) ws /\ Good ws).

  Definition AlignedLog (r : ProcessId * Process) ws :=
    LogCovered d (bodyWrites d false (snd r)) ws /\ Good ws.

  Lemma rowRuns_logs_aligned rows e logs :
    Forall (fun r => In r (edgeRows d) /\ process_owner (snd r) = owner) rows ->
    FrameFits e -> aggregate (snd (rowRuns e rows)) = Done logs ->
    Forall2 AlignedLog rows logs.
  Proof.
    intro H. revert e logs. induction H as [|r rows [Member O] H IH]; intros e logs F Run.
    - cbn [rowRuns executeProcesses snd aggregate] in Run.
      injection Run as <-. constructor.
    - rewrite rowRuns_cons in Run. cbn [snd aggregate] in Run.
      unfold activationTag in Run.
      destruct (runEdgeProcess d height e (snd r)) as [[a ws]| | | |] eqn:R;
        destruct (aggregate (snd (rowRuns (activationNext e (snd r)) rows))) eqn:T;
        cbn [next snd failure joinFailure raiseError] in Run; try discriminate.
      injection Run as <-. constructor.
      + exact (native_log _ _ _ _ (edge_row_member r Member) O F R).
      + eapply IH; [exact (activation_next_fits e (snd r) (edge_row_member r Member) O F)|exact T].
  Qed.

  Lemma aligned_logs_regions rows logs : ActivationRows d owner rows ->
    Forall2 AlignedLog rows logs ->
    ForallOrdPairs LogRegionsDisjoint logs /\ Forall Good logs.
  Proof.
    intros H A. induction A as [|r ws rows logs W A IH].
    - split; constructor.
    - destruct H as [N V]. inversion N as [|? ? Not Nd]; subst.
      inversion V as [|? ? [R O] Tail]; subst.
      destruct (IH ltac:(split; assumption)) as [Pairs Goods].
      split; constructor; auto.
      + clear IH Pairs Goods N V Nd. revert Not Tail. induction A as [|s vs rows logs Z A IH];
          intros Not Tail; [constructor|].
        inversion Tail as [|? ? [S U] Rest]; subst. constructor.
        * eapply (exclusive_process_logs_conditional d r s ws vs).
          -- exact (proj1 (proj2 (proj2 (proj2 (proj2 valid))))).
          -- apply filter_In in R. tauto.
          -- apply filter_In in S. tauto.
          -- intro Eq. apply Not. cbn. auto.
          -- exact (proj1 W).
          -- exact (proj1 Z).
         * apply IH; [intro I; apply Not; cbn; auto|exact Rest].
      + exact (proj2 W).
  Qed.

  Theorem activateEdges_success_logs rows e after logs :
    ActivationRows d owner rows -> FrameFits e ->
    activateEdges d height e (map snd rows) = Done (after,logs) ->
    Forall2 AlignedLog rows logs /\
    ForallOrdPairs LogRegionsDisjoint logs /\ Forall Good logs.
  Proof.
    intros H F Run. assert (A : Forall2 AlignedLog rows logs).
    { eapply rowRuns_logs_aligned.
      - exact (proj2 H).
      - exact F.
      - rewrite rowRuns_native. unfold activateEdges in Run.
        destruct (activateProcesses d height e (map snd rows)) as [a labels]. cbn in *.
        destruct (aggregate labels) eqn:T; cbn in Run; try discriminate.
        now injection Run as <- <-. }
    split; [exact A|]. now apply (aligned_logs_regions rows logs H A).
  Qed.
End Native.
