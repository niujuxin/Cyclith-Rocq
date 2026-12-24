From Stdlib Require Import FMapPositive.
Require Export Cyclith.Runtime.Core.Result Cyclith.Runtime.Core.Patch.
Require Export Cyclith.Activation.Spec.Storage.
Require Import Cyclith.Check.Clock.
Require Import Cyclith.Activation.Proofs.InstanceState.
Require Import Cyclith.Activation.Proofs.StorageLaws.
Import ListNotations.

(* State contracts belong to the callee's ID space at an opaque boundary. *)
Record StateBoundary := {
  boundary_state : FlopsState -> Prop;
  boundary_patch : FlopsUpdate -> Prop;
  boundary_preserves : forall old upd, boundary_state old -> boundary_patch upd ->
    boundary_state (trsT old upd)
}.
Definition EtrsState := InstanceId -> option StateBoundary.
Definition emptyEtrs : EtrsState := fun _ => None.

(* A checked import supplies its own state predicate and a sound executable
   recognizer. Completeness is unnecessary: rejection may be conservative. *)
Record CheckedBoundary := {
  checked_boundary : StateBoundary;
  check_state : HMap -> bool;
  check_state_sound : forall m, check_state m = true ->
    boundary_state checked_boundary m
}.
Definition CheckedEtrs := InstanceId -> option CheckedBoundary.
Definition checkedStates (external : CheckedEtrs) : EtrsState :=
  fun i => option_map checked_boundary (external i).
Definition checkedRecognizers (external : CheckedEtrs) :=
  fun i => option_map check_state (external i).

Inductive TreeFitsEtrs (d : TypedDesign) (etrs : EtrsState)
    (i : InstanceId) (m : HMap) : Prop :=
| FitsOpaque : forall valid, etrs i = Some valid -> boundary_state valid m -> TreeFitsEtrs d etrs i m
| FitsInline : etrs i = None -> forall e,
    entry d i = Some e -> EnvFits d i (enter m) ->
    (forall j, In j (selected_children e) <-> exists t, child m j = Some t) ->
    (forall j t, child m j = Some t -> TreeFitsEtrs d etrs j t) ->
    TreeFitsEtrs d etrs i m.

Theorem TreeFitsEtrs_empty d i m :
  TreeFitsEtrs d emptyEtrs i m <-> TreeFits d i m.
Proof.
  split.
  - induction 1 as [i m valid E V|i m E e D V C H IH]; [discriminate|].
    econstructor; eauto.
  - induction 1 as [i m e D V C H IH].
    eapply FitsInline; [reflexivity|exact D|exact V|exact C|exact IH].
Qed.

(* The ordinary initialTree remains Cyclith's empty skeleton. For etrs slots,
   mount the caller's opaque flops directly and do not inspect their IDs. *)
Fixpoint initialTreeEtrs (d : TypedDesign) (etrs : EtrsState)
    (opaque : InstanceId -> option HMap) (fuel : nat) (i : InstanceId) : option HMap :=
  match etrs i with
  | Some _ => opaque i
  | None => match fuel with
    | O => None
    | S n => match entry d i with
      | None => None
      | Some e => populate (selected_children e) (initialTreeEtrs d etrs opaque n)
      end
    end
  end.

Lemma initialTreeEtrs_empty d opaque n i :
  initialTreeEtrs d emptyEtrs opaque n i = skeleton d n i.
Proof.
  revert i. induction n; intro i; cbn [initialTreeEtrs emptyEtrs skeleton]; auto.
  destruct (entry d i) as [e|]; auto.
  induction (selected_children e) as [|j js IHjs]; cbn [populate]; auto.
  now rewrite IHn, IHjs.
Qed.

Lemma populate_boundary ids f m : populate ids f = Some m ->
  enter m = emptyEnv /\
  (forall j, In j ids <-> exists t, child m j = Some t) /\
  (forall j t, child m j = Some t -> f j = Some t).
Proof.
  revert m. induction ids as [|j ids IH]; intros m; cbn [populate].
  - intros [= <-]. split; [reflexivity|]. split.
    + intro k. split; [contradiction|intros [t T]; rewrite child_empty in T; discriminate].
    + intros k t. rewrite child_empty. discriminate.
  - destruct (f j) as [t|] eqn:T, (populate ids f) as [v|] eqn:V; try discriminate.
    intros [= <-]. destruct (IH v eq_refl) as [A [C H]].
    rewrite enter_install. split; [exact A|]. split.
    + intro k. cbn [In]. destruct (instance_id_eq_dec j k) as [<-|D].
      * split; [intro; exists t; apply child_install|auto].
      * setoid_rewrite (sibling v j k t D). rewrite <- C. tauto.
    + intros k u. destruct (instance_id_eq_dec j k) as [<-|D].
      * rewrite child_install. now intros [= <-].
      * rewrite sibling by assumption. apply H.
Qed.

Theorem initialTreeEtrs_sound d etrs opaque n i m :
  (forall j valid t, etrs j = Some valid -> opaque j = Some t -> boundary_state valid t) ->
  initialTreeEtrs d etrs opaque n i = Some m -> TreeFitsEtrs d etrs i m.
Proof.
  intro Opaque. revert i m. induction n as [|n IH]; intros i m;
    cbn [initialTreeEtrs]; destruct (etrs i) as [valid|] eqn:B.
  - intro E. eapply FitsOpaque; eauto.
  - discriminate.
  - intro E. eapply FitsOpaque; eauto.
  - destruct (entry d i) as [e|] eqn:E; [|discriminate].
    intro P. apply populate_boundary in P as [V [C H]].
    eapply FitsInline; [exact B|exact E| |exact C|].
    + rewrite V. apply empty_fits.
    + intros j t T. apply IH. now apply H.
Qed.

Definition rootInstance d := ne_head (design_roots d).
Definition InputKey d (clocks : list SymbolId) i s :=
  i = rootInstance d /\ ~ In s clocks /\ exists p,
    In p (map snd (port_table d)) /\ port_owner p = i /\
    port_direction p = PortInput /\ port_internal p = s /\ exists decl,
    table_lookup symbol_id_eq_dec s (symbol_table d) = Some decl /\
    symbol_owner decl = InstanceOwner i /\ value_role decl = InputStorage.

Definition OutputKey d i s := i = rootInstance d /\ exists p,
  In p (map snd (port_table d)) /\ port_owner p = i /\
  port_direction p = PortOutput /\ port_internal p = s.

Definition EdgeWritten d i s := exists row span,
  In row (edgeRows d) /\ process_owner (snd row) = i /\
  In span (bodyWrites d false (snd row)) /\ storage span = s.

Definition CombWritten d s := exists f span,
  In f (combFlows d) /\ In span (sinks f) /\ storage span = s.

Definition FlopsKey d i s := EdgeWritten d i s /\ ~ CombWritten d s /\
  exists decl, table_lookup symbol_id_eq_dec s (symbol_table d) = Some decl /\
    symbol_owner decl = InstanceOwner i /\ symbol_lifetime decl = StaticLifetime /\
    (value_role decl = MutableVariable \/ value_role decl = OutputStorage).

(* Quantify over raw map keys too, so no undeclared key can evade validation. *)
Definition KeysWithin (allowed : SymbolId -> Prop) (m : HMap) :=
  forall k v, PositiveMap.find k (variables m) = Some v ->
    exists s, k = symbolKey s /\ allowed s.

Definition PortStateFits d i (allowed : SymbolId -> Prop) (m : HMap) :=
  EnvFits d i (enter m) /\ KeysWithin allowed m /\
  forall j, child m j = None.

Definition InputsFit d clocks m :=
  PortStateFits d (rootInstance d) (InputKey d clocks (rootInstance d)) m.
Definition OutputsFit d m :=
  PortStateFits d (rootInstance d) (OutputKey d (rootInstance d)) m.

Inductive FlopsKeys (d : TypedDesign) (etrs : EtrsState)
    (i : InstanceId) (m : HMap) : Prop :=
| FlopsOpaque : forall valid, etrs i = Some valid -> boundary_state valid m -> FlopsKeys d etrs i m
| FlopsInline : etrs i = None -> KeysWithin (FlopsKey d i) m ->
    (forall j t, child m j = Some t ->
      (exists e, entry d i = Some e /\ In j (selected_children e)) /\ FlopsKeys d etrs j t) ->
    FlopsKeys d etrs i m.

(* Updates need only constrain present nodes; full state additionally has the
   complete selected skeleton. Missing input/flop values are deliberately OK. *)
Definition FlopsFit d etrs i m := TreeFitsEtrs d etrs i m /\ FlopsKeys d etrs i m.

(* Cycle state contains data inputs as well as flops. FlopsFit applies to
   the assembled carrier before the root input overlay. *)
Definition CycleStateFit d clocks etrs inputs state :=
  InputsFit d clocks inputs /\ exists assembled,
    FlopsFit d etrs (rootInstance d) assembled /\
    state = save assembled (Build_Env
      (overlayValues (variables assembled) (variables inputs)) (PositiveMap.empty Value)).

Inductive UpdateFits (d : TypedDesign) (etrs : EtrsState)
    (i : InstanceId) (m : HMap) : Prop :=
| UpdateOpaque : forall valid, etrs i = Some valid -> boundary_patch valid m ->
    UpdateFits d etrs i m
| UpdateInline : etrs i = None -> EnvFits d i (enter m) ->
    KeysWithin (FlopsKey d i) m ->
    (forall j t, child m j = Some t ->
      (exists e, entry d i = Some e /\ In j (selected_children e)) /\ UpdateFits d etrs j t) ->
    UpdateFits d etrs i m.

Lemma input_flops_disjoint d clocks i s : InputKey d clocks i s ->
  FlopsKey d i s -> False.
Proof.
  intros I F.
  destruct I as [_ [_ [p [_ [_ [_ [_ [inputDecl [Linput [_ Role]]]]]]]]]].
  destruct F as [_ [_ [decl [L [_ [_ R]]]]]].
  assert (decl = inputDecl) by congruence. subst decl. destruct R; congruence.
Qed.

Theorem inputs_flops_no_overlap d clocks inputs flops :
  InputsFit d clocks inputs ->
  KeysWithin (FlopsKey d (rootInstance d)) flops ->
  forall k v w, PositiveMap.find k (variables inputs) = Some v ->
    PositiveMap.find k (variables flops) = Some w -> False.
Proof.
  intros [_ [I _]] F k v w V W.
  destruct (I k v V) as [s [K S]]. destruct (F k w W) as [t [L T]].
  assert (s = t) by (apply symbolKey_inj; congruence). subst t.
  exact (input_flops_disjoint d clocks (rootInstance d) s S T).
Qed.
