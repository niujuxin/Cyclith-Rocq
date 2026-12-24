From Stdlib Require Import List Sorting.Permutation FMapFacts FMapPositive.
Require Import Cyclith.Runtime.Edge.EdgePhase.
Require Import Cyclith.Runtime.Trace.DriverRegions.
Require Import Cyclith.Activation.Spec.Storage.
Require Import Cyclith.Activation.Exec.Statement.
Require Import Cyclith.Activation.Spec.Statement.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Runtime.Core.Result.
Import ListNotations.

(* A process is atomic even on failure: its tag is retained, but none of its
   tentative writes become the starting state of the next process. *)
Definition processNext (e : Env) (ws : Writes) : Env :=
  match commitWrites e ws with Done f => f | _ => e end.
Definition processTag (e : Env) (ws : Writes) : Result unit :=
  take ignored <- commitWrites e ws; Done tt.

Definition ProcessRegionsDisjoint : list Writes -> Prop :=
  ForallOrdPairs LogRegionsDisjoint.

Lemma log_regions_disjoint_symmetric a b :
  LogRegionsDisjoint a b -> LogRegionsDisjoint b a.
Proof. intros D x i B A. exact (D x i A B). Qed.

Lemma process_regions_disjoint_permutation xs ys :
  Permutation xs ys -> ProcessRegionsDisjoint xs -> ProcessRegionsDisjoint ys.
Proof.
  unfold ProcessRegionsDisjoint. induction 1; intro D; [exact D| | |auto].
  - inversion D as [|? ? F T]; subst. constructor; [|now apply IHPermutation].
    eapply Permutation_Forall; eassumption.
  - inversion D as [|? ? F T]; subst. inversion T as [|? ? G U]; subst.
    rewrite Forall_cons_iff in F. destruct F as [Y F].
    constructor; [|now constructor]. constructor;
      [now apply log_regions_disjoint_symmetric|exact G].
Qed.

Lemma commitProcesses_cons e ws rest :
  commitProcesses e (ws :: rest) =
    (fst (commitProcesses (processNext e ws) rest),
     processTag e ws :: snd (commitProcesses (processNext e ws) rest)).
Proof.
  cbn [commitProcesses]. unfold processNext, processTag.
  destruct (commitWrites e ws); destruct (commitProcesses _ rest); reflexivity.
Qed.

Section Generic.
  Context (Good : Writes -> Prop) (Fits : Env -> Prop).

  Context (commit_preserves_fits : forall e ws f,
    Fits e -> Good ws -> commitWrites e ws = Done f -> Fits f).

  (* Respectfulness includes failure labels, not just successful payloads. *)
  Context (commit_respects_equiv : forall e f ws,
    Fits e -> Fits f -> Good ws -> EnvEquiv e f ->
    processTag e ws = processTag f ws /\
    EnvEquiv (processNext e ws) (processNext f ws)).

  (* Each log keeps its own tag in either order. This formulation explicitly
     uses rollback states, and therefore also covers one or two failed logs. *)
  Context (commit_pair_swap : forall e a b,
    Fits e -> Good a -> Good b -> LogRegionsDisjoint a b ->
    processTag e a = processTag (processNext e b) a /\
    processTag (processNext e a) b = processTag e b /\
    EnvEquiv (processNext (processNext e a) b)
             (processNext (processNext e b) a)).

  Lemma processNext_fits e ws : Fits e -> Good ws -> Fits (processNext e ws).
  Proof.
    intros F G. unfold processNext. destruct (commitWrites e ws) eqn:C;
      try exact F. eapply commit_preserves_fits; eassumption.
  Qed.

  Lemma commitProcesses_fits e logs :
    Fits e -> Forall Good logs -> Fits (fst (commitProcesses e logs)).
  Proof.
    intros F G. revert e F. induction G; intros e F; [exact F|].
    rewrite commitProcesses_cons. cbn [fst]. apply IHG.
    now apply processNext_fits.
  Qed.

  Lemma commitProcesses_respects_equiv e f logs :
    Fits e -> Fits f -> Forall Good logs -> EnvEquiv e f ->
    EnvEquiv (fst (commitProcesses e logs)) (fst (commitProcesses f logs)) /\
    snd (commitProcesses e logs) = snd (commitProcesses f logs).
  Proof.
    intros E F G. revert e f E F. induction G as [|ws rest G GS IH];
      intros e f E F Q; [split; [exact Q|reflexivity]|].
    rewrite !commitProcesses_cons. cbn [fst snd].
    destruct (commit_respects_equiv e f ws E F G Q) as [T N].
    destruct (IH _ _ (processNext_fits _ _ E G)
      (processNext_fits _ _ F G) N) as [V R]. split; [exact V|now rewrite T, R].
  Qed.

  Lemma commitProcesses_regions_swap e a b rest :
    Fits e -> Good a -> Good b -> Forall Good rest -> LogRegionsDisjoint a b ->
    EnvEquiv (fst (commitProcesses e (a :: b :: rest)))
             (fst (commitProcesses e (b :: a :: rest))) /\
    Permutation (snd (commitProcesses e (a :: b :: rest)))
                (snd (commitProcesses e (b :: a :: rest))).
  Proof.
    intros F A B GS D.
    destruct (commit_pair_swap e a b F A B D) as [T [U V]].
    destruct (commitProcesses_respects_equiv _ _ rest
      (processNext_fits _ _ (processNext_fits _ _ F A) B)
      (processNext_fits _ _ (processNext_fits _ _ F B) A) GS V) as [Q R].
    rewrite !commitProcesses_cons. cbn [fst snd]. split; [exact Q|].
    rewrite <- T, U, R. apply perm_swap.
  Qed.

  Theorem commitProcesses_regions_permutation e logs logs' :
    Fits e -> Forall Good logs -> ProcessRegionsDisjoint logs ->
    Permutation logs logs' ->
    EnvEquiv (fst (commitProcesses e logs)) (fst (commitProcesses e logs')) /\
    Permutation (snd (commitProcesses e logs)) (snd (commitProcesses e logs')).
  Proof.
    intros F G D P. revert e F G D.
    induction P as [|ws xs ys P IH|a b rest|xs ys zs P IH Q JH];
      intros e F G D.
    - split; [intros k; reflexivity|constructor].
    - inversion G as [|? ? W GS]; subst.
      inversion D as [|? ? DS DT]; subst.
      rewrite !commitProcesses_cons. cbn [fst snd].
      destruct (IH _ (processNext_fits _ _ F W) GS DT) as [V R].
      split; [exact V|now constructor].
    - inversion G as [|? ? B GS]; subst. inversion GS as [|? ? A RS]; subst.
      inversion D as [|? ? DS DT]; subst.
      rewrite Forall_cons_iff in DS. destruct DS as [BA _].
      now apply commitProcesses_regions_swap.
    - destruct (IH e F G D) as [V R].
      destruct (JH e F (Permutation_Forall P G)
        (process_regions_disjoint_permutation _ _ P D)) as [W S].
      split.
      + intros k. transitivity (lookup (fst (commitProcesses e ys)) k);
          [apply V|apply W].
      + now transitivity (snd (commitProcesses e ys)).
  Qed.

  Corollary commitProcesses_regions_failure_permutation e logs logs' :
    Fits e -> Forall Good logs -> ProcessRegionsDisjoint logs ->
    Permutation logs logs' ->
    failure (aggregate (snd (commitProcesses e logs))) =
    failure (aggregate (snd (commitProcesses e logs'))).
  Proof.
    intros F G D P. apply aggregate_error_permutation.
    exact (proj2 (commitProcesses_regions_permutation e logs logs' F G D P)).
  Qed.

  (* The stronger theorem above relates final rollback states even on error;
     this corollary exposes the usual successful-aggregate interface. *)
  Corollary commitProcesses_regions_success e logs logs' labels :
    Fits e -> Forall Good logs -> ProcessRegionsDisjoint logs ->
    Permutation logs logs' ->
    aggregate (snd (commitProcesses e logs)) = Done labels ->
    (exists labels', aggregate (snd (commitProcesses e logs')) = Done labels') /\
    EnvEquiv (fst (commitProcesses e logs)) (fst (commitProcesses e logs')).
  Proof.
    intros F G D P S.
    pose proof (commitProcesses_regions_failure_permutation e logs logs' F G D P) as E.
    rewrite S in E. cbn [failure] in E.
    split; [|exact (proj1 (commitProcesses_regions_permutation e logs logs' F G D P))].
    destruct (aggregate (snd (commitProcesses e logs'))); try discriminate; eauto.
  Qed.
End Generic.

Module ProcessMapProperties := FMapFacts.OrdProperties PositiveMap.

(* Extensional environments may contain different empty map nodes. Sorting
   makes their element enumerations canonical, so projection is Leibniz equal. *)
Lemma projectValues_env_equiv allowed e f :
  EnvEquiv e f -> projectValues allowed e = projectValues allowed f.
Proof.
  intro E. unfold projectValues.
  assert (M : PositiveMap.Equal (own e) (own f)).
  { intros k. specialize (E (InstanceSlot (symbolOfKey k))).
    cbn [lookup] in E. now rewrite symbolOfKey_inverse in E. }
  pose proof (ProcessMapProperties.elements_Equal_eqlistA M) as L.
  assert (V : PositiveMap.elements (own e) = PositiveMap.elements (own f)).
  { induction L as [|[k v] [j w] xs ys H T IH]; [reflexivity|].
    destruct H as [K V]. cbn in K, V. subst. reflexivity. }
  now rewrite V.
Qed.
