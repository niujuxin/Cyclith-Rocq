From Stdlib Require Import List FMapPositive Sorting.Permutation Bool String.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Activation.Exec.SzBits.
Require Import Cyclith.Activation.Exec.Statement.
Require Import Cyclith.Activation.Exec.Deposit.
Require Import Cyclith.Activation.Spec.Address.
Require Import Cyclith.Activation.Spec.Deposit.
Require Import Cyclith.Activation.Spec.Statement.
Require Import Cyclith.Activation.Spec.Operands.
Require Import Cyclith.Activation.Spec.Storage.
Require Import Cyclith.Check.Drivers.
Require Export Cyclith.Runtime.Core.Initial.
Require Import Cyclith.Activation.Proofs.Statement.
Require Import Cyclith.Activation.Spec.Trace.
Require Import Cyclith.Activation.Proofs.Trace.
Require Import Cyclith.Activation.Proofs.Operands.
Require Import Cyclith.Activation.Proofs.StorageLaws.
Import ListNotations.
Local Open Scope bool_scope.

(* Atomic per-process execution. A failed step publishes neither state nor
   log, but its label is retained and every remaining process is checked. *)
Fixpoint executeProcesses {S P L} (step : P -> S -> Result (S * L))
    (current : S) (ps : list P) : S * list (Result L) :=
  match ps with
  | [] => (current, [])
  | p :: rest =>
      let result := step p current in
      let nextState := match result with Done (after, _) => after | _ => current end in
      let '(last, labels) := executeProcesses step nextState rest in
      (last, (take run <- result; Done (snd run)) :: labels)
  end.

Theorem executeProcesses_rollback {S P L} step (current : S) (p : P) rest :
  (forall after : S * L, step p current <> Done after) ->
  fst (executeProcesses step current (p :: rest)) =
    fst (executeProcesses step current rest).
Proof.
  intro F. cbn [executeProcesses]. destruct (step p current) as [[after log]| | | |];
    [exfalso; eapply F; reflexivity| | | |];
    destruct (executeProcesses step current rest); reflexivity.
Qed.

(* A reusable lock-step simulation: successful steps preserve the chosen
   observation relation and log; failed steps have exactly the same label.
   This is an explicit obligation, not a consequence of StaticValid here. *)
Definition StepSimulation {S T P L} (R : S -> T -> Prop)
    (left : P -> S -> Result (S * L)) (right : P -> T -> Result (T * L)) :=
  forall p s t, R s t ->
  match left p s, right p t with
  | Done (s', a), Done (t', b) => R s' t' /\ a = b
  | a, b => failure a = failure b /\ failure a <> None
  end.

Theorem executeProcesses_simulation {S T P L} (R : S -> T -> Prop)
    (left : P -> S -> Result (S * L)) (right : P -> T -> Result (T * L)) ps s t :
  StepSimulation R left right -> R s t ->
  R (fst (executeProcesses left s ps)) (fst (executeProcesses right t ps)) /\
  snd (executeProcesses left s ps) = snd (executeProcesses right t ps).
Proof.
  intros Sim. revert s t. induction ps as [|p rest IH]; intros s t Rel;
    [cbn; auto|].
  specialize (Sim p s t Rel) as H. cbn [executeProcesses].
  destruct (left p s) as [[s' a]| | | |];
    destruct (right p t) as [[t' b]| | | |]; cbn [failure] in H;
    try (destruct H as [H F]; congruence).
  1: { destruct H as [Rel' <-]. specialize (IH s' t' Rel').
    destruct (executeProcesses left s' rest), (executeProcesses right t' rest).
    cbn in *. intuition congruence. }
  all: specialize (IH s t Rel);
    destruct (executeProcesses left s rest), (executeProcesses right t rest);
    cbn in *; intuition congruence.
Qed.

(* The reference runs each process against one fixed snapshot. Its successful
   effect may be a traced blocking replay, not a whole-symbol overwrite. *)
Definition isolatedStep {P E T L} (isolated : P -> Result E)
    (replay : T -> E -> T) (log : E -> L) p current : Result (T * L) :=
  take effect <- isolated p; Done (replay current effect, log effect).

Corollary executeProcesses_isolated {S T P E L} (R : S -> T -> Prop)
    (native : P -> S -> Result (S * L)) (isolated : P -> Result E)
    replay (log : E -> L) ps s t :
  StepSimulation R native (isolatedStep isolated replay log) -> R s t ->
  R (fst (executeProcesses native s ps))
    (fst (executeProcesses (isolatedStep isolated replay log) t ps)) /\
  aggregate (snd (executeProcesses native s ps)) =
    aggregate (snd (executeProcesses (isolatedStep isolated replay log) t ps)).
Proof.
  intros Sim Rel. destruct (executeProcesses_simulation R native
    (isolatedStep isolated replay log) ps s t Sim Rel) as [H Eql].
  split; [exact H|now rewrite Eql].
Qed.

Theorem executeProcesses_isolated_labels {P E T L} (isolated : P -> Result E)
    (replay : T -> E -> T) (log : E -> L) ps current :
  snd (executeProcesses (isolatedStep isolated replay log) current ps) =
    map (fun p => take effect <- isolated p; Done (log effect)) ps.
Proof.
  revert current. induction ps as [|p rest IH]; intros current; [reflexivity|].
  cbn [executeProcesses map]. destruct (isolated p) eqn:Iso.
  all: match goal with
    | |- context[executeProcesses _ ?mid ?tail] =>
      specialize (IH mid);
      destruct (executeProcesses (isolatedStep isolated replay log) mid tail);
      cbn [fst snd] in *; unfold isolatedStep; rewrite Iso;
      cbn [next snd]; now rewrite IH
    end.
Qed.

(* In particular the simulation discharges equality with the aggregate of
   isolated results, including all failures, without assuming success. *)
Corollary executeProcesses_isolated_aggregate {S T P E L} (R : S -> T -> Prop)
    (native : P -> S -> Result (S * L)) (isolated : P -> Result E)
    replay (log : E -> L) ps s t :
  StepSimulation R native (isolatedStep isolated replay log) -> R s t ->
  aggregate (snd (executeProcesses native s ps)) =
    aggregate (map (fun p => take effect <- isolated p; Done (log effect)) ps).
Proof.
  intros Sim Rel. destruct (executeProcesses_simulation R native
    (isolatedStep isolated replay log) ps s t Sim Rel) as [_ H].
  now rewrite H, executeProcesses_isolated_labels.
Qed.

Definition runEdgeProcess d height settled (p : Process) : Result (Env * Writes) :=
  take result <- activate d height p settled;
  match fst result with
  | FellThrough after => Done (after, snd result)
  | Returned _ => Invalid end.

Definition activateProcesses d height current ps :=
  executeProcesses (fun p e => runEdgeProcess d height e p) current ps.

Definition activateEdges d height current (ps : list Process) : Result (Env * list Writes) :=
  let '(after, results) := activateProcesses d height current ps in
  take logs <- aggregate results; Done (after, logs).

Theorem activateProcesses_failure_rollback d height current p rest :
  (forall after, runEdgeProcess d height current p <> Done after) ->
  fst (activateProcesses d height current (p :: rest)) =
    fst (activateProcesses d height current rest).
Proof.
  unfold activateProcesses. apply (executeProcesses_rollback
    (fun p e => runEdgeProcess d height e p) current p rest).
Qed.

Theorem activateEdges_failure d height current ps :
  failure (activateEdges d height current ps) =
    errors (snd (activateProcesses d height current ps)).
Proof.
  unfold activateEdges. destruct (activateProcesses d height current ps)
    as [after labels]. cbn [snd]. rewrite <- aggregate_failure.
  destruct (aggregate labels); reflexivity.
Qed.

(* A failed per-process log leaves current intact. Its error is retained
   while later logs are checked. No ordered NBA log is flattened. *)
Fixpoint commitProcesses (current : Env) (logs : list Writes)
    : Env * list (Result unit) :=
  match logs with
  | [] => (current, [])
  | ws :: rest =>
      let result := commitWrites current ws in
      let nextState := match result with Done after => after | _ => current end in
      let '(last, results) := commitProcesses nextState rest in
      (last, (take ignored <- result; Done tt) :: results)
  end.

Definition commitEdges current logs : Result Env :=
  let '(after, results) := commitProcesses current logs in
  take ignored <- aggregate results; Done after.

Definition projectValues (allowed : SymbolId -> bool) (e : Env) : HMap :=
  Node (fold_right (fun kv acc =>
    if allowed (symbolOfKey (fst kv)) then PositiveMap.add (fst kv) (snd kv) acc else acc)
    (PositiveMap.empty Value) (PositiveMap.elements (own e))) (PositiveMap.empty HMap).

Definition localEdges d owner := map snd (filter
  (fun row => sameInstance owner (process_owner (snd row))) (edgeRows d)).

Theorem projectValues_allowed allowed e k v :
  PositiveMap.find k (variables (projectValues allowed e)) = Some v ->
  allowed (symbolOfKey k) = true.
Proof.
  unfold projectValues. cbn [variables].
  induction (PositiveMap.elements (own e)) as [|[key value] tail IH]; cbn.
  - rewrite PositiveMap.gempty. discriminate.
  - destruct (allowed (symbolOfKey key)) eqn:A; [|exact IH].
    destruct (Pos.eq_dec k key) as [->|D].
    + intros _. exact A.
    + rewrite PositiveMap.gso by congruence. exact IH.
Qed.

(* Successful native activation admits a dynamic trace at the very same
   height, with the same fresh frame, final environment and ordered NBA log. *)
Theorem activation_traced d height settled p after ws :
  runEdgeProcess d height settled p = Done (after, ws) ->
  exists events, TracedActivation d height p settled (FellThrough after) ws events.
Proof.
  unfold runEdgeProcess. intro H.
  destruct (activate d height p settled) as [[out log]| | | |] eqn:E;
    cbn in H; try discriminate.
  destruct out; try discriminate. injection H as <- <-.
  now apply traced_activation_exact.
Qed.

Definition edgeLocal d owner height snapshot : Result FlopsUpdate :=
  take runs <- activateEdges d height (enter snapshot) (localEdges d owner);
  (* Process-local storage expires before the shared NBA phase. *)
  take after <- commitEdges (freshFrame (fst runs)) (snd runs);
  let update := projectValues (flopsKeyb d owner) after in
  if localCheck d owner (flopsKeyb d owner) update then Done update else Invalid.

Theorem projectFlops_keys d owner after :
  KeysWithin (FlopsKey d owner) (projectValues (flopsKeyb d owner) after).
Proof.
  intros k v V. exists (symbolOfKey k). split.
  - symmetry. apply symbolOfKey_inverse.
  - apply flopsKeyb_sound. eapply projectValues_allowed; exact V.
Qed.

Theorem checkedFlops_env d owner m :
  localCheck d owner (flopsKeyb d owner) m = true -> EnvFits d owner (enter m).
Proof.
  intros C [s|s] v V.
  - change (PositiveMap.find (symbolKey s) (variables m) = Some v) in V.
    pose proof (localCheck_present d owner (flopsKeyb d owner) m _ _ C V)
      as [K [decl [l [D [L F]]]]].
    apply flopsKeyb_sound in K. destruct K as [_ [_ [other [D' [O [T Role]]]]]].
    assert (decl = other) by congruence. subst other.
    exists l. split; [|exact F].
    unfold SlotLayout. exists (symbolOfKey (symbolKey s)),decl.
    split; [exact D|]. split; [|exact L].
    unfold slotOf. rewrite O. destruct Role as [R|R]; rewrite R;
      destruct (instance_id_eq_dec owner owner); try contradiction;
      f_equal; unfold symbolOfKey,symbolKey; destruct s; cbn; now rewrite N.pos_pred_succ.
  - change (PositiveMap.find (symbolKey s) (PositiveMap.empty Value) = Some v) in V.
    rewrite PositiveMap.gempty in V. discriminate.
Qed.

Theorem edgeLocal_valid d owner height snapshot update :
  edgeLocal d owner height snapshot = Done update ->
  EnvFits d owner (enter update) /\ KeysWithin (FlopsKey d owner) update.
Proof.
  unfold edgeLocal.
  destruct (activateEdges d height (enter snapshot) (localEdges d owner))
    as [runs| | | |]; cbn -[localCheck projectValues]; try discriminate.
  destruct (commitEdges (freshFrame (fst runs)) (snd runs)) as [after| | | |]; cbn -[localCheck projectValues]; try discriminate.
  destruct (localCheck d owner (flopsKeyb d owner)
    (projectValues (flopsKeyb d owner) after)) eqn:C; try discriminate.
  intros [= <-].
  split; [now apply checkedFlops_env|apply projectFlops_keys].
Qed.

(* An opaque occurrence stops recursion through its entire subtree. *)
Fixpoint edgeTree d (external : InstanceId -> option (Result FlopsUpdate))
    fuel height owner (settled : HMap) : Result FlopsUpdate :=
  match external owner with
  | Some update => update
  | None => match fuel with
    | O => Invalid
    | S n => match entry d owner with
      | None => Invalid
      | Some occurrence =>
          let hereResult := edgeLocal d owner height settled in
          let children := map (fun j =>
            take snapshot <- fetch (child settled j);
            take update <- edgeTree d external n height j snapshot;
            Done (j, update)) (selected_children occurrence) in
          take updates <- aggregate ((take u <- hereResult; Done (owner,u)) :: children);
          match updates with
          | [] => Invalid
          | (_,here) :: below => Done (fold_right
              (fun pair tree => install tree (fst pair) (snd pair)) here below)
          end
      end
    end
  end.

Record PortDescriptor := {
  port_desc_name : string;
  port_desc_layout : Layout;
  port_desc_symbol : SymbolId
}.

Definition extractOutput (p : PortDescriptor) (settled : HMap) : Result Value :=
  take v <- fetch (PositiveMap.find (symbolKey (port_desc_symbol p)) (variables settled));
  checked (port_desc_layout p) v.

Definition assembleOutputs (ports : list PortDescriptor) (values : list Value) : OutputsState :=
  fold_left (fun out pair =>
    save out (bind (enter out) (InstanceSlot (port_desc_symbol (fst pair))) (snd pair)))
    (combine ports values) emptyTree.

Definition extractOutputs (ports : list PortDescriptor) (settled : HMap) : Result OutputsState :=
  take values <- aggregate (map (fun p => extractOutput p settled) ports);
  Done (assembleOutputs ports values).

Definition EdgePhase d external height ports (settled : HMap)
    : Result (FlopsUpdate * OutputsState) :=
  (* Only children may be opaque. In particular an external root must not
     bypass all native edge activations. *)
  match external (rootInstance d) with
  | Some _ => Invalid
  | None =>
  let update := edgeTree d external (List.length (instance_table d)) height
    (rootInstance d) settled in
  let outputs := extractOutputs ports settled in
  take both <- aggregate [update; outputs];
  match both with [u;o] => Done (u,o) | _ => Invalid end
  end.

Theorem EdgePhase_root_external d external height ports settled update :
  external (rootInstance d) = Some update ->
  EdgePhase d external height ports settled = Invalid.
Proof. intro E. unfold EdgePhase. now rewrite E. Qed.

Theorem activation_native d height settled p after ws :
  runEdgeProcess d height settled p = Done (after, ws) ->
  FiniteExecution d (process_owner p) (process_body p)
    (freshFrame settled) (FellThrough after) ws.
Proof.
  unfold runEdgeProcess, activate. intros H.
  destruct (runStmt d (process_owner p) height (process_body p) (freshFrame settled))
    as [[out log]| | | |] eqn:E; cbn in H; try discriminate.
  destruct out; try discriminate. injection H as <- <-.
  exists height. now apply statement_exact.
Qed.

Theorem commit_failure_rollback current ws rest :
  (forall after, commitWrites current ws <> Done after) ->
  fst (commitProcesses current (ws :: rest)) = fst (commitProcesses current rest).
Proof.
  intro F. cbn [commitProcesses]. destruct (commitWrites current ws) eqn:E;
    [exfalso; eapply F; reflexivity| | | |];
    destruct (commitProcesses current rest); reflexivity.
Qed.

(* Separate whole slots across logs. A root write can create a binding or
   change its shape; lane separation alone would not protect a sibling
   partial write's presence and bounds checks. Failed preparation has no
   footprint because it never consults storage. *)
Definition writeSlots (w : Address * Value) : list Slot :=
  match fst w with
  | RootAt _ k => [k]
  | _ => match prepare (fst w) (snd w) with
         | Done pieces => map (fun p => slot (leaf (region p))) pieces
         | _ => [] end
  end.

Definition logSlots (ws : Writes) : list Slot := flat_map writeSlots ws.

Definition LogSlotsDisjoint (a b : Writes) : Prop :=
  forall k, In k (logSlots a) -> ~ In k (logSlots b).

Definition CommitSlotsDisjoint : list Writes -> Prop :=
  ForallOrdPairs LogSlotsDisjoint.

Local Lemma log_slots_symmetric a b : LogSlotsDisjoint a b -> LogSlotsDisjoint b a.
Proof. intros D k B A. exact (D k A B). Qed.

Local Lemma commit_slots_permutation logs logs' :
  Permutation logs logs' -> CommitSlotsDisjoint logs -> CommitSlotsDisjoint logs'.
Proof.
  unfold CommitSlotsDisjoint. induction 1; intro D; [exact D| | |auto].
  - inversion D as [|? ? F T]; subst. constructor; [|now apply IHPermutation].
    eapply Permutation_Forall; eassumption.
  - inversion D as [|? ? F T]; subst. inversion T as [|? ? G U]; subst.
    rewrite Forall_cons_iff in F. destruct F as [Y F].
    constructor; [|now constructor]. constructor; [now apply log_slots_symmetric|exact G].
Qed.

Local Lemma positive_add_commute {A} (m : PositiveMap.t A) i j x y :
  i <> j -> PositiveMap.add j y (PositiveMap.add i x m) =
            PositiveMap.add i x (PositiveMap.add j y m).
Proof.
  revert j m. induction i; intros j m D; destruct j, m;
    cbn [PositiveMap.add]; try reflexivity; try contradiction;
    f_equal; apply IHi; congruence.
Qed.

Local Lemma bind_slots_commute e k j x y : k <> j ->
  bind (bind e k x) j y = bind (bind e j y) k x.
Proof.
  intros D. destruct e, k, j; cbn [bind]; try reflexivity;
    f_equal; apply positive_add_commute; intro E; apply symbolKey_inj in E;
    congruence.
Qed.

Local Lemma depositOne_bind_outside e p k x :
  slot (leaf (region p)) <> k ->
  depositOne (bind e k x) p =
    (take after <- depositOne e p; Done (bind after k x)).
Proof.
  intro D. unfold depositOne, readLeaf, writeLeaf.
  rewrite lookup_other by congruence.
  destruct (lookup e (slot (leaf (region p)))) as [v|]; [|reflexivity].
  destruct (leafAt (positions (leaf (region p))) v) as [bits|]; [|reflexivity].
  cbn [fetch next]. destruct (_ && _); [|reflexivity].
  destruct (replaceLeaf _ _ _) as [updated|]; [|reflexivity].
  cbn [option_map require next]. f_equal. apply bind_slots_commute. congruence.
Qed.

Local Lemma deposit_bind_outside e pieces k x :
  ~ In k (map (fun p => slot (leaf (region p))) pieces) ->
  deposit (bind e k x) pieces =
    (take after <- deposit e pieces; Done (bind after k x)).
Proof.
  revert e. induction pieces as [|p rest IH]; intros e D; [reflexivity|].
  cbn [deposit map In] in *. rewrite depositOne_bind_outside by intuition.
  destruct (depositOne e p); cbn [next]; try reflexivity. apply IH. intuition.
Qed.

Local Lemma store_bind_outside e a v k x :
  ~ In k (writeSlots (a,v)) ->
  store (bind e k x) a v = (take after <- store e a v; Done (bind after k x)).
Proof.
  destruct a as [l j|l a r|l aa]; cbn [store writeSlots fst snd In]; intro D.
  - destruct (checked l v); cbn [next]; try reflexivity.
    f_equal. apply bind_slots_commute. intuition.
  - destruct (prepare (Within l a r) v); cbn [next]; try reflexivity.
    now apply deposit_bind_outside.
  - destruct (prepare (Joined l aa) v); cbn [next]; try reflexivity.
    now apply deposit_bind_outside.
Qed.

Local Lemma commitWrites_bind_outside e ws k x :
  ~ In k (logSlots ws) ->
  commitWrites (bind e k x) ws =
    (take after <- commitWrites e ws; Done (bind after k x)).
Proof.
  revert e. induction ws as [|[a v] rest IH]; intros e D; [reflexivity|].
  change (~ In k (writeSlots (a,v) ++ logSlots rest)) in D.
  rewrite in_app_iff in D. cbn [commitWrites].
  rewrite store_bind_outside by intuition.
  destruct (store e a v); cbn [next]; try reflexivity. apply IH. intuition.
Qed.

Local Definition applyBindings := fold_left (fun e kv => bind e (fst kv) (snd kv)).

Local Lemma deposit_bindings e pieces after : deposit e pieces = Done after ->
  exists updates : list (Slot * Value), after = applyBindings updates e /\
    Forall (fun kv => In (fst kv) (map (fun p => slot (leaf (region p))) pieces)) updates.
Proof.
  revert e. induction pieces as [|p rest IH]; intros e D.
  - injection D as <-. exists []; split; [reflexivity|constructor].
  - cbn [deposit] in D. apply next_done in D. destruct D as [mid [W T]].
    unfold depositOne, writeLeaf in W.
    destruct (readLeaf e (leaf (region p))) as [bits|]; cbn [fetch next] in W; try discriminate.
    destruct (_ && _) in W; try discriminate.
    destruct (lookup e (slot (leaf (region p)))) as [old|]; cbn [option_map require] in W; try discriminate.
    destruct (replaceLeaf _ _ _) as [v|]; cbn [option_map require] in W; try discriminate.
    injection W as <-. destruct (IH _ T) as [updates [-> F]].
    exists ((slot (leaf (region p)),v) :: updates). split; [reflexivity|].
    constructor; [now left|]. eapply Forall_impl; [|exact F]. intros; now right.
Qed.

Local Lemma store_bindings e a v after : store e a v = Done after ->
  exists updates : list (Slot * Value), after = applyBindings updates e /\
    Forall (fun kv => In (fst kv) (writeSlots (a,v))) updates.
Proof.
  destruct a as [l k|l a r|l aa]; cbn [store writeSlots fst snd].
  - destruct (checked l v) as [x| | | |]; cbn [next]; try discriminate.
    injection 1 as <-. exists [(k,x)]. split; [reflexivity|].
    constructor; [now left|constructor].
  - destruct (prepare (Within l a r) v); cbn [next]; try discriminate. apply deposit_bindings.
  - destruct (prepare (Joined l aa) v); cbn [next]; try discriminate. apply deposit_bindings.
Qed.

Local Lemma commitWrites_bindings e ws after : commitWrites e ws = Done after ->
  exists updates : list (Slot * Value), after = applyBindings updates e /\
    Forall (fun kv => In (fst kv) (logSlots ws)) updates.
Proof.
  revert e. induction ws as [|[a v] rest IH]; intros e D.
  - injection D as <-. exists []; split; [reflexivity|constructor].
  - cbn [commitWrites] in D. apply next_done in D. destruct D as [mid [W T]].
    destruct (store_bindings _ _ _ _ W) as [first [-> F]].
    destruct (IH _ T) as [tail [-> G]]. exists (first ++ tail).
    split; [symmetry; apply fold_left_app|]. change (Forall
      (fun kv => In (fst kv) (writeSlots (a,v) ++ logSlots rest)) (first ++ tail)).
    apply Forall_app. split; eapply Forall_impl; [|exact F| |exact G];
      intros; apply in_app_iff; auto.
Qed.

Local Lemma commitWrites_bindings_outside e ws updates :
  Forall (fun kv => ~ In (fst kv) (logSlots ws)) updates ->
  commitWrites (applyBindings updates e) ws =
    (take after <- commitWrites e ws; Done (applyBindings updates after)).
Proof.
  intros F. revert e. induction F as [|[k x] rest D F IH]; intros e;
    cbn [applyBindings fold_left fst snd] in *.
  - destruct (commitWrites e ws); reflexivity.
  - rewrite IH, commitWrites_bind_outside by exact D.
    destruct (commitWrites e ws); reflexivity.
Qed.

Local Lemma commitWrites_after_disjoint e a b after :
  LogSlotsDisjoint a b ->
  commitWrites e a = Done after ->
  exists updates, after = applyBindings updates e /\
    Forall (fun kv => In (fst kv) (logSlots a)) updates /\
    commitWrites after b =
      (take other <- commitWrites e b; Done (applyBindings updates other)).
Proof.
  intros D A. destruct (commitWrites_bindings _ _ _ A) as [updates [-> F]].
  exists updates. split; [reflexivity|]. split; [exact F|].
  apply commitWrites_bindings_outside.
  eapply Forall_impl; [|exact F]. intros kv K. now apply D.
Qed.

Local Lemma applyBindings_bind e updates k x :
  Forall (fun kv => k <> fst kv) updates ->
  applyBindings updates (bind e k x) = bind (applyBindings updates e) k x.
Proof.
  intros F. revert e. induction F as [|[j y] rest D F IH]; intros e;
    cbn [applyBindings fold_left fst snd] in *; [reflexivity|].
  rewrite bind_slots_commute by exact D. apply IH.
Qed.

Local Lemma applyBindings_commute e first second :
  (forall a b, In a first -> In b second -> fst a <> fst b) ->
  applyBindings second (applyBindings first e) =
  applyBindings first (applyBindings second e).
Proof.
  revert e. induction first as [|[k x] rest IH]; intros e D;
    cbn [applyBindings fold_left fst snd]; [reflexivity|].
  rewrite IH by (intros; eapply D; [now right|eassumption]).
  rewrite applyBindings_bind; [reflexivity|].
  apply Forall_forall. intros b B. exact (D (k,x) b (or_introl eq_refl) B).
Qed.

Local Lemma commitProcesses_swap current a b rest :
  LogSlotsDisjoint a b ->
  fst (commitProcesses current (a :: b :: rest)) =
    fst (commitProcesses current (b :: a :: rest)) /\
  Permutation (snd (commitProcesses current (a :: b :: rest)))
              (snd (commitProcesses current (b :: a :: rest))).
Proof.
  intros D. cbn [commitProcesses].
  destruct (commitWrites current a) as [afterA| | | |] eqn:A;
    destruct (commitWrites current b) as [afterB| | | |] eqn:B.
  all: rewrite ?A, ?B.
  all: try (pose proof (commitWrites_after_disjoint current a b afterA D A)
    as [updates [EA [FA DA]]]; rewrite B in DA; cbn [next] in DA; rewrite DA).
  all: try (pose proof (commitWrites_after_disjoint current b a afterB
    ltac:(intros k KB KA; exact (D k KA KB)) B)
    as [updatesB [EB [FB DB]]]; rewrite A in DB; cbn [next] in DB; rewrite DB).
  1: { rewrite EA, EB. rewrite applyBindings_commute.
       2: { intros kvB kvA KB KA E. rewrite Forall_forall in FA, FB.
            apply (D (fst kvA) (FA _ KA)). rewrite <- E. exact (FB _ KB). }
       destruct (commitProcesses _ rest); split; [reflexivity|apply perm_swap]. }
  all: destruct (commitProcesses _ rest); split; [reflexivity|apply perm_swap].
Qed.

(* The returned labels follow process order, but permuting the logs only
   permutes these labels. This also covers schedules with rolled-back logs. *)
Theorem commitProcesses_permutation current logs logs' :
  CommitSlotsDisjoint logs -> Permutation logs logs' ->
  fst (commitProcesses current logs) = fst (commitProcesses current logs') /\
  Permutation (snd (commitProcesses current logs))
              (snd (commitProcesses current logs')).
Proof.
  intros D P. revert current D. induction P as [|ws l l' P IH|a b rest|l m r P IH Q JH];
    intros current D.
  - split; [reflexivity|constructor].
  - inversion D as [|? ? F T]; subst. cbn [commitProcesses].
    match goal with
    | |- context[commitProcesses ?mid l] =>
        specialize (IH mid T);
        destruct (commitProcesses mid l), (commitProcesses mid l')
    end.
    destruct IH as [E R]. cbn in *. split; [exact E|now constructor].
  - inversion D as [|? ? F T]; subst. apply commitProcesses_swap.
    now apply Forall_cons_iff in F as [F _].
  - destruct (IH current D) as [E R].
    pose proof (commit_slots_permutation _ _ P D) as M.
    destruct (JH current M) as [F S]. split; [congruence|now transitivity (snd (commitProcesses current m))].
Qed.

Theorem commitProcesses_failure_permutation current logs logs' :
  CommitSlotsDisjoint logs -> Permutation logs logs' ->
  failure (aggregate (snd (commitProcesses current logs))) =
    failure (aggregate (snd (commitProcesses current logs'))).
Proof.
  intros D P. apply aggregate_error_permutation.
  exact (proj2 (commitProcesses_permutation current logs logs' D P)).
Qed.

(* No failed log can occur in a successful aggregate. Consequently the
   rollback executor then agrees with sequential Cyclith Commits, log by log. *)
Theorem commitProcesses_success_native current logs :
  (exists labels, aggregate (snd (commitProcesses current logs)) = Done labels) ->
  Commits current (concat logs) (fst (commitProcesses current logs)).
Proof.
  revert current. induction logs as [|ws rest IH]; intros current H.
  - cbn [commitProcesses concat Commits]. reflexivity.
  - cbn [commitProcesses] in *.
    destruct (commitWrites current ws) as [mid| | | |] eqn:W;
      destruct (commitProcesses _ rest) as [last results] eqn:R;
      cbn [fst snd next] in *.
    all: try (destruct H as [labels H]; cbn [aggregate] in H;
      destruct (aggregate results); discriminate).
    assert (S : exists labels, aggregate results = Done labels).
    { destruct H as [labels H]. cbn [aggregate] in H.
      destruct (aggregate results) eqn:A; try discriminate. eauto. }
    specialize (IH mid). rewrite R in IH. cbn in IH.
    apply commit_exact. cbn [concat]. rewrite commit_append, W. cbn [next].
    apply commit_exact. now apply IH.
Qed.

Theorem commitEdges_success_native current logs after :
  commitEdges current logs = Done after ->
  Commits current (concat logs) after.
Proof.
  unfold commitEdges.
  destruct (commitProcesses current logs)
    as [last results] eqn:C.
  destruct (aggregate results) eqn:A; cbn [next]; try discriminate.
  injection 1 as <-.
  pose proof (commitProcesses_success_native current logs) as H.
  rewrite C in H. cbn in H. apply H. eauto.
Qed.

(* Commit-only reordering; activation reordering needs a separate simulation
   proof. Whole-slot separation is deliberately stronger than lane separation. *)
Theorem commitEdges_permutation current logs logs' :
  Permutation logs logs' -> CommitSlotsDisjoint logs ->
  commitEdges current logs = commitEdges current logs'.
Proof.
  intros P D. unfold commitEdges.
  pose proof (commitProcesses_permutation current logs logs' D P) as H.
  destruct (commitProcesses current logs)
    as [after labels].
  destruct (commitProcesses current logs')
    as [after' labels'].
  cbn in H. destruct H as [E L]. subst after'.
  pose proof (aggregate_error_permutation labels labels' L) as F.
  destruct (aggregate labels), (aggregate labels'); cbn in *; congruence.
Qed.

Theorem commitProcesses_trsT_permutation old allowed current logs logs' :
  CommitSlotsDisjoint logs -> Permutation logs logs' ->
  trsT old (projectValues allowed (fst (commitProcesses current logs))) =
    trsT old (projectValues allowed (fst (commitProcesses current logs'))).
Proof.
  intros D P. now rewrite (proj1 (commitProcesses_permutation current logs logs' D P)).
Qed.

Theorem EdgePhase_outputs_settled d external height ports settled u o :
  EdgePhase d external height ports settled = Done (u,o) ->
  extractOutputs ports settled = Done o.
Proof.
  unfold EdgePhase. destruct (external (rootInstance d)); [discriminate|].
  destruct (edgeTree d external (Datatypes.length (instance_table d))
    height (rootInstance d) settled), (extractOutputs ports settled);
    cbn; try discriminate. now injection 1 as <- <-.
Qed.

(* Whenever two enumerations both succeed, their outputs are uniquely fixed
   by extraction from the same settled snapshot. *)
Theorem EdgePhase_success_outputs_unique d external height ports settled
    u v o1 o2 :
  EdgePhase d external height ports settled = Done (u,o1) ->
  EdgePhase d external height ports settled = Done (v,o2) -> o1 = o2.
Proof.
  intros H1 H2. pose proof (EdgePhase_outputs_settled _ _ _ _ _ _ _ H1) as O1.
  pose proof (EdgePhase_outputs_settled _ _ _ _ _ _ _ H2) as O2.
  congruence.
Qed.
