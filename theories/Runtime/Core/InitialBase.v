From Stdlib Require Import List Bool FMapPositive.
Require Export Cyclith.Runtime.Core.State.
Require Import Cyclith.Check.Clock.
Require Import Cyclith.Activation.Proofs.Operands.
Require Import Cyclith.Activation.Proofs.StorageLaws.
Import ListNotations.

Definition symbolOfKey k := SymId (Pos.pred_N k).
Definition instanceOfKey k := InstId (Pos.pred_N k).
Definition sameInstance i j := if instance_id_eq_dec i j then true else false.
Definition sameSymbol i j := if symbol_id_eq_dec i j then true else false.

Definition inputKeyb d clocks i s :=
  sameInstance i (rootInstance d) && negb (memberb symbol_id_eq_dec s clocks) &&
  existsb (fun row => let p := snd row in
    sameInstance (port_owner p) i && sameSymbol (port_internal p) s &&
    match port_direction p with PortInput => true | _ => false end) (port_table d) &&
  match table_lookup symbol_id_eq_dec s (symbol_table d) with
  | Some decl => match symbol_owner decl, value_role decl with
    | InstanceOwner j, InputStorage => sameInstance i j | _, _ => false end
  | None => false end.

Definition flopsKeyb_scan d i s :=
  existsb (fun row => sameInstance (process_owner (snd row)) i &&
    existsb (fun span => sameSymbol (storage span) s) (bodyWrites d false (snd row))) (edgeRows d) &&
  negb (existsb (fun f => existsb (fun span => sameSymbol (storage span) s) (sinks f)) (combFlows d)) &&
  match table_lookup symbol_id_eq_dec s (symbol_table d) with
  | Some decl => match symbol_owner decl, symbol_lifetime decl, value_role decl with
    | InstanceOwner j, StaticLifetime, (MutableVariable | OutputStorage) => sameInstance i j
    | _, _, _ => false end
  | None => false end.

(* Write summaries are independent of runtime values.  Keep them outside
   symbol and tree traversals so reduction computes each summary only once. *)
Definition writtenMap (xs : list SymbolId) : PositiveMap.t unit :=
  fold_right (fun s m => PositiveMap.add (symbolKey s) tt m)
    (PositiveMap.empty unit) xs.
Definition writtenb (m : PositiveMap.t unit) s :=
  match PositiveMap.find (symbolKey s) m with Some _ => true | None => false end.

(* fold_right preserves table_lookup's first-key policy, even for malformed
   tables with duplicate keys; no well-formedness premise is needed. *)
Definition symbolMap (xs : FiniteTable SymbolId Symbol) :=
  fold_right (fun row m => PositiveMap.add (symbolKey (fst row)) (snd row) m)
    (PositiveMap.empty Symbol) xs.

Lemma symbolMap_lookup xs s : PositiveMap.find (symbolKey s) (symbolMap xs) =
  table_lookup symbol_id_eq_dec s xs.
Proof.
  induction xs as [|[k v] xs IH]; cbn [symbolMap fold_right fst snd table_lookup].
  - apply PositiveMap.gempty.
  - destruct (symbol_id_eq_dec s k) as [->|D].
    + apply PositiveMap.gss.
    + rewrite PositiveMap.gso; [exact IH|].
      intro E. apply D. symmetry. now apply symbolKey_inj.
Qed.
Definition combWrittenMap d := writtenMap
  (flat_map (fun f => map storage (sinks f)) (combFlows d)).
Definition edgeWrittenMap d i := writtenMap
  (flat_map (fun row => if instance_id_eq_dec (process_owner (snd row)) i
    then map storage (bodyWrites d false (snd row)) else []) (edgeRows d)).

Lemma writtenMap_exact xs s : writtenb (writtenMap xs) s = true <-> In s xs.
Proof.
  induction xs as [|x xs IH]; unfold writtenb, writtenMap in *; cbn [fold_right].
  - rewrite PositiveMap.gempty. cbn. split; [discriminate|contradiction].
  - destruct (symbol_id_eq_dec x s) as [->|D].
    + rewrite PositiveMap.gss. cbn. tauto.
    + rewrite PositiveMap.gso by (intro E; apply D; now apply symbolKey_inj).
      rewrite IH. cbn. intuition.
Qed.

Lemma combWrittenMap_exact d s :
  writtenb (combWrittenMap d) s = true <-> CombWritten d s.
Proof.
  unfold combWrittenMap. rewrite writtenMap_exact. unfold CombWritten.
  rewrite in_flat_map. split.
  - intros [f [F S]]. apply in_map_iff in S as [span [<- S]]. eauto.
  - intros [f [span [F [S <-]]]]. exists f. split; auto. now apply in_map.
Qed.

Lemma edgeWrittenMap_exact d i s :
  writtenb (edgeWrittenMap d i) s = true <-> EdgeWritten d i s.
Proof.
  unfold edgeWrittenMap. rewrite writtenMap_exact. unfold EdgeWritten.
  rewrite in_flat_map. split.
  - intros [row [R S]]. destruct (instance_id_eq_dec (process_owner (snd row)) i);
      [|contradiction]. apply in_map_iff in S as [span [<- S]]. exists row, span. auto.
  - intros [row [span [R [O [S <-]]]]]. exists row. split; auto.
    destruct (instance_id_eq_dec (process_owner (snd row)) i); [now apply in_map|congruence].
Qed.

Definition flopsKeybIndexed symbols comb edge i s :=
  writtenb edge s && negb (writtenb comb s) &&
  match PositiveMap.find (symbolKey s) symbols with
  | Some decl => match symbol_owner decl, symbol_lifetime decl, value_role decl with
    | InstanceOwner j, StaticLifetime, (MutableVariable | OutputStorage) => sameInstance i j
    | _, _, _ => false end
  | None => false end.

Definition flopsKeybWith d := flopsKeybIndexed (symbolMap (symbol_table d)).

Definition flopsKeyb d i :=
  flopsKeybWith d (combWrittenMap d) (edgeWrittenMap d i) i.

Definition localCheck d (i : InstanceId) allowed m :=
  forallb (fun kv => let s := symbolOfKey (fst kv) in
    allowed s && match table_lookup symbol_id_eq_dec s (symbol_table d) with
    | Some decl => match layoutOf d (List.length (type_table d)) (symbol_type decl) with
      | Some l => conforms l (snd kv) | None => false end
    | None => false end) (PositiveMap.elements (variables m)).

(* Whole-symbol disjointness (routeA) is a property of the design, independent of supplied values.
   Opaque imports own their internals; inline traversal must be complete. *)
Definition routeALocalb_scan d i := forallb (fun row =>
  if instance_id_eq_dec (process_owner (snd row)) i then
    forallb (fun span => negb (existsb (fun f => existsb
      (fun sink => sameSymbol (storage sink) (storage span)) (sinks f))
      (combFlows d))) (bodyWrites d false (snd row))
  else true) (edgeRows d).

Definition routeALocalbWith d comb i := forallb (fun row =>
  if instance_id_eq_dec (process_owner (snd row)) i then
    forallb (fun span => negb (writtenb comb (storage span)))
      (bodyWrites d false (snd row))
  else true) (edgeRows d).
Definition routeALocalb d := routeALocalbWith d (combWrittenMap d).

Definition routeAEligiblebWith d comb (external : InstanceId -> option (HMap -> bool)) :=
  fix go fuel i :=
  match external i with
  | Some _ => true
  | None => match fuel with
    | O => false
    | S n => match entry d i with
      | None => false
      | Some e => routeALocalbWith d comb i &&
          forallb (go n) (selected_children e)
      end
    end
  end.

Definition routeAEligibleb d := routeAEligiblebWith d (combWrittenMap d).

Inductive RouteAEligible d (external : InstanceId -> option (HMap -> bool)) i : Prop :=
| RouteAOpaque valid : external i = Some valid -> RouteAEligible d external i
| RouteAInline e : external i = None -> entry d i = Some e ->
    (forall s, EdgeWritten d i s -> ~ CombWritten d s) ->
    (forall j, In j (selected_children e) -> RouteAEligible d external j) ->
    RouteAEligible d external i.

Definition noChildren m := match m with Node _ cs =>
  match PositiveMap.elements cs with [] => true | _ => false end end.

Definition disjointValues m n := forallb (fun kv =>
  match PositiveMap.find (fst kv) (variables n) with None => true | Some _ => false end)
  (PositiveMap.elements (variables m)).

Lemma symbolOfKey_inverse k : symbolKey (symbolOfKey k) = k.
Proof. unfold symbolOfKey, symbolKey. pose proof (N.succ_pos_pred k) as H. rewrite <- N.succ_pos_spec in H. now injection H. Qed.
Lemma instanceOfKey_inverse k : instanceKey (instanceOfKey k) = k.
Proof. unfold instanceOfKey, instanceKey. pose proof (N.succ_pos_pred k) as H. rewrite <- N.succ_pos_spec in H. now injection H. Qed.

Lemma sameInstance_exact i j : sameInstance i j = true <-> i = j.
Proof. unfold sameInstance. destruct (instance_id_eq_dec i j); intuition discriminate. Qed.
Lemma sameSymbol_exact i j : sameSymbol i j = true <-> i = j.
Proof. unfold sameSymbol. destruct (symbol_id_eq_dec i j); intuition discriminate. Qed.

Lemma memberb_exact {A} dec (x : A) xs : memberb dec x xs = true <-> In x xs.
Proof.
  unfold memberb. destruct (in_dec dec x xs); intuition discriminate.
Qed.

Lemma flopsKeyb_scan_eq d i s : flopsKeyb d i s = flopsKeyb_scan d i s.
Proof.
  unfold flopsKeyb, flopsKeybWith, flopsKeybIndexed, flopsKeyb_scan.
  rewrite symbolMap_lookup.
  assert (E : writtenb (edgeWrittenMap d i) s =
    existsb (fun row => sameInstance (process_owner (snd row)) i &&
      existsb (fun span => sameSymbol (storage span) s) (bodyWrites d false (snd row))) (edgeRows d)).
  { apply eq_true_iff_eq. rewrite edgeWrittenMap_exact. unfold EdgeWritten.
    rewrite existsb_exists. split.
    - intros [row [span [R [O [S K]]]]]. exists row. split; auto.
      apply andb_true_iff. split; [now apply sameInstance_exact|].
      apply existsb_exists. exists span. split; auto. now apply sameSymbol_exact.
    - intros [row [R B]]. apply andb_true_iff in B as [O B].
      apply sameInstance_exact in O. apply existsb_exists in B as [span [S K]].
      apply sameSymbol_exact in K. exists row, span; auto. }
  assert (C : writtenb (combWrittenMap d) s =
    existsb (fun f => existsb (fun span => sameSymbol (storage span) s) (sinks f)) (combFlows d)).
  { apply eq_true_iff_eq. rewrite combWrittenMap_exact. unfold CombWritten.
    rewrite existsb_exists. split.
    - intros [f [span [F [S K]]]]. exists f. split; auto.
      apply existsb_exists. exists span. split; auto. now apply sameSymbol_exact.
    - intros [f [F B]]. apply existsb_exists in B as [span [S K]].
      apply sameSymbol_exact in K. eauto. }
  now rewrite E, C.
Qed.

Lemma initial_forallb_ext {A} (f g : A -> bool) xs :
  (forall x, f x = g x) -> forallb f xs = forallb g xs.
Proof. intro E. induction xs; cbn; [reflexivity|now rewrite E, IHxs]. Qed.

Lemma routeALocalb_scan_eq d i : routeALocalb d i = routeALocalb_scan d i.
Proof.
  unfold routeALocalb, routeALocalbWith, routeALocalb_scan.
  apply initial_forallb_ext. intro row.
  destruct (instance_id_eq_dec (process_owner (snd row)) i); [|reflexivity].
  apply initial_forallb_ext. intro span. f_equal. apply eq_true_iff_eq.
  rewrite combWrittenMap_exact. unfold CombWritten. rewrite existsb_exists.
  split.
  - intros [f [sink [F [S K]]]]. exists f. split; auto.
    apply existsb_exists. exists sink. split; auto. now apply sameSymbol_exact.
  - intros [f [F B]]. apply existsb_exists in B as [sink [S K]].
    apply sameSymbol_exact in K. eauto.
Qed.

Theorem inputKeyb_sound d clocks i s : inputKeyb d clocks i s = true ->
  InputKey d clocks i s.
Proof.
  unfold inputKeyb. rewrite !andb_true_iff.
  intros [[[R C] P] D]. apply sameInstance_exact in R.
  apply negb_true_iff in C. apply existsb_exists in P as [[pid p] [P B]].
  cbn in B. apply andb_true_iff in B as [B Dir].
  apply andb_true_iff in B as [Owner Internal].
  apply sameInstance_exact in Owner. apply sameSymbol_exact in Internal.
  destruct (port_direction p) eqn:Direction; [|discriminate].
  destruct (table_lookup _ _ _) as [decl|] eqn:L; [|discriminate].
  destruct (symbol_owner decl) as [j|j|j|j] eqn:O;
    destruct (value_role decl) eqn:V; try discriminate.
  apply sameInstance_exact in D. subst j.
  split; [exact R|]. split.
  - intro I. pose proof (proj2 (memberb_exact symbol_id_eq_dec s clocks) I). congruence.
  - exists p. split; [apply in_map_iff; exists (pid,p); auto|].
    split; [exact Owner|]. split; [exact Direction|]. split; [exact Internal|].
    exists decl. auto.
Qed.

Theorem flopsKeyb_sound d i s : flopsKeyb d i s = true -> FlopsKey d i s.
Proof.
  rewrite flopsKeyb_scan_eq. unfold flopsKeyb_scan. rewrite !andb_true_iff. intros [[E C] D].
  apply existsb_exists in E as [row [R E]].
  apply andb_true_iff in E as [Owner E]. apply sameInstance_exact in Owner.
  apply existsb_exists in E as [span [S E]]. apply sameSymbol_exact in E.
  apply negb_true_iff in C.
  destruct (table_lookup _ _ _) as [decl|] eqn:L; [|discriminate].
  destruct (symbol_owner decl) as [j|j|j|j] eqn:O;
    destruct (symbol_lifetime decl) eqn:T;
    destruct (value_role decl) eqn:V; try discriminate;
    apply sameInstance_exact in D; subst j.
  all: split; [exists row, span; auto|].
  all: split.
  all: try (exists decl; repeat split; auto).
  all: intros [f [sink [F [S' K]]]];
    assert (B : existsb (fun f => existsb
      (fun span => sameSymbol (storage span) s) (sinks f)) (combFlows d) = true).
  all: try (apply existsb_exists; exists f; split; [exact F|];
    apply existsb_exists; exists sink; split; [exact S'|];
    apply sameSymbol_exact; exact K).
  all: congruence.
Qed.

Theorem routeALocalb_sound d i : routeALocalb d i = true ->
  forall s, EdgeWritten d i s -> ~ CombWritten d s.
Proof.
  rewrite routeALocalb_scan_eq. unfold routeALocalb_scan. rewrite forallb_forall.
  intros H s [row [span [R [O [S K]]]]] [f [sink [F [T E]]]].
  specialize (H row R). rewrite O in H.
  destruct (instance_id_eq_dec i i); [|contradiction].
  rewrite forallb_forall in H. specialize (H span S).
  apply negb_true_iff in H.
  assert (C : existsb (fun f => existsb
    (fun sink => sameSymbol (storage sink) (storage span)) (sinks f)) (combFlows d) = true).
  { apply existsb_exists. exists f. split; [exact F|].
    apply existsb_exists. exists sink. split; [exact T|].
    apply sameSymbol_exact. congruence. }
  congruence.
Qed.

Theorem routeAEligibleb_sound d external n i :
  routeAEligibleb d external n i = true -> RouteAEligible d external i.
Proof.
  revert i. induction n as [|n IH]; intro i; cbn [routeAEligibleb routeAEligiblebWith];
    destruct (external i) as [valid|] eqn:B.
  - intro. now apply (RouteAOpaque _ _ _ valid).
  - discriminate.
  - intro. now apply (RouteAOpaque _ _ _ valid).
  - destruct (entry d i) as [e|] eqn:E; [|discriminate].
    rewrite andb_true_iff. intros [L C].
    eapply RouteAInline; [exact B|exact E|now apply routeALocalb_sound|].
    rewrite forallb_forall in C. intros j J. apply IH. now apply C.
Qed.

(* These laws quantify over every raw key, including keys absent from the IR. *)
Theorem localCheck_present d i allowed m k v :
  localCheck d i allowed m = true ->
  PositiveMap.find k (variables m) = Some v ->
  allowed (symbolOfKey k) = true /\ exists decl l,
    table_lookup symbol_id_eq_dec (symbolOfKey k) (symbol_table d) = Some decl /\
    AtLayout d (symbol_type decl) l /\ ValueFits l v.
Proof.
  intros C V. unfold localCheck in C. rewrite forallb_forall in C.
  apply PositiveMap.elements_correct in V.
  specialize (C (k,v) V). cbn in C.
  apply andb_true_iff in C as [A C]. split; [exact A|].
  destruct (table_lookup _ _ _) as [decl|] eqn:D; [|discriminate].
  destruct (layoutOf _ _ _) as [l|] eqn:L; [|discriminate].
  exists decl, l. split; [reflexivity|]. split.
  - exists (List.length (type_table d)). now apply layoutOf_sound.
  - now apply conforms_exact.
Qed.

Theorem localCheck_keys d i allowed m : localCheck d i allowed m = true ->
  KeysWithin (fun s => allowed s = true) m.
Proof.
  intros C k v V. exists (symbolOfKey k). split.
  - symmetry. apply symbolOfKey_inverse.
  - exact (proj1 (localCheck_present d i allowed m k v C V)).
Qed.

Theorem disjointValues_exact m n : disjointValues m n = true <->
  forall k v, PositiveMap.find k (variables m) = Some v ->
    PositiveMap.find k (variables n) = None.
Proof.
  unfold disjointValues. rewrite forallb_forall. split.
  - intros H k v V. apply PositiveMap.elements_correct in V.
    specialize (H (k,v) V). cbn in H.
    destruct (PositiveMap.find k (variables n)); congruence.
  - intros H [k v] V. cbn.
    apply PositiveMap.elements_complete in V. now rewrite (H k v V).
Qed.

Corollary checked_input_keys d clocks i m :
  localCheck d i (inputKeyb d clocks i) m = true ->
  KeysWithin (InputKey d clocks i) m.
Proof.
  intros C k v V. destruct (localCheck_keys d i _ m C k v V) as [s [K S]].
  exists s. split; [exact K|now apply inputKeyb_sound].
Qed.

Corollary checked_flops_keys d i m :
  localCheck d i (flopsKeyb d i) m = true -> KeysWithin (FlopsKey d i) m.
Proof.
  intros C k v V. destruct (localCheck_keys d i _ m C k v V) as [s [K S]].
  exists s. split; [exact K|now apply flopsKeyb_sound].
Qed.

Theorem noChildren_sound m : noChildren m = true -> forall j, child m j = None.
Proof.
  destruct m as [vs cs]. unfold noChildren.
  destruct (PositiveMap.elements cs) as [|kv rest] eqn:E; [|discriminate].
  intros _ j. unfold child. destruct (PositiveMap.find (instanceKey j) cs) eqn:F; auto.
  apply PositiveMap.elements_correct in F. rewrite E in F. contradiction.
Qed.

Theorem checked_inputs_fit d clocks m :
  localCheck d (rootInstance d) (inputKeyb d clocks (rootInstance d)) m = true ->
  noChildren m = true -> InputsFit d clocks m.
Proof.
  intros C N. split.
  - intros [s|s] v V; [|change (PositiveMap.find (symbolKey s) (PositiveMap.empty Value) = Some v) in V;
      rewrite PositiveMap.gempty in V; discriminate].
    change (PositiveMap.find (symbolKey s) (variables m) = Some v) in V.
    destruct (localCheck_present _ _ _ _ _ _ C V) as [A [decl [l [D [L F]]]]].
    assert (K : symbolOfKey (symbolKey s) = s).
    { apply symbolKey_inj. apply symbolOfKey_inverse. }
    rewrite K in D, A. apply inputKeyb_sound in A.
    destruct A as [_ [_ [p [_ [_ [_ [_ [decl' [D' [O R]]]]]]]]]].
    assert (decl = decl') by congruence. subst decl'.
    exists l. split; [|exact F]. exists s, decl. split; [exact D|]. split; [|exact L].
    unfold slotOf. rewrite R, O. destruct (instance_id_eq_dec _ _); congruence.
  - split; [now apply checked_input_keys|now apply noChildren_sound].
Qed.

(* The external checker belongs to the independently imported child, so
   none of the child's internal IDs are interpreted in d. Missing entire
   inline trees are allowed: this constructor supplies their empty skeleton. *)
Definition assembleFlopsWith d comb symbols (external : InstanceId -> option (HMap -> bool)) :=
  fix go fuel i (old : HMap) : Result HMap :=
  match external i with
  | Some valid => if valid old then Done old else Invalid
  | None => match fuel with
    | O => Invalid
    | S n => match entry d i with
      | None => Invalid
      | Some e =>
        let edge := edgeWrittenMap d i in
        if localCheck d i (flopsKeybIndexed symbols comb edge i) old &&
           forallb (fun kv => memberb instance_id_eq_dec (instanceOfKey (fst kv))
             (selected_children e))
             (let 'Node _ cs := old in PositiveMap.elements cs)
        then
          take children <- collect (fun j =>
            take t <- match external j, child old j with
            | Some _, None => Invalid
            | _, existing =>
                go n j
                  (match existing with Some t => t | None => emptyTree end)
            end; Done (j,t)) (selected_children e);
          Done (fold_right (fun jt m => install m (fst jt) (snd jt))
            (Node (variables old) (PositiveMap.empty HMap)) children)
        else Invalid
      end
    end
  end.

Definition assembleFlops d :=
  assembleFlopsWith d (combWrittenMap d) (symbolMap (symbol_table d)).

Definition initialCycle d clocks external (inputs : InputsState) (flops : FlopsState)
    : Result HMap :=
  let comb := combWrittenMap d in
  let symbols := symbolMap (symbol_table d) in
  if routeAEligiblebWith d comb external (List.length (instance_table d)) (rootInstance d) then
  let root := rootInstance d in
  (* etrs is a table of children, never a replacement for the root. *)
  match external root with
  | Some _ => Invalid
  | None =>
    if localCheck d root (inputKeyb d clocks root) inputs && noChildren inputs &&
       disjointValues inputs flops
    then take state <- assembleFlopsWith d comb symbols external (List.length (instance_table d)) root flops;
      Done (save state (Build_Env (overlayValues (variables state) (variables inputs))
        (PositiveMap.empty Value)))
    else Invalid
  end else Invalid.

Theorem initialCycle_bad_inputs d clocks external inputs flops :
  localCheck d (rootInstance d) (inputKeyb d clocks (rootInstance d)) inputs = false ->
  initialCycle d clocks external inputs flops = Invalid.
Proof.
  intro E. unfold initialCycle; cbn zeta.
  fold (routeAEligibleb d external); fold (assembleFlops d external).
  destruct (routeAEligibleb _ _ _ _); [|reflexivity].
  destruct (external (rootInstance d)); auto.
  now rewrite E.
Qed.

Theorem initialCycle_overlap d clocks external inputs flops :
  disjointValues inputs flops = false -> initialCycle d clocks external inputs flops = Invalid.
Proof.
  intro E. unfold initialCycle; cbn zeta.
  fold (routeAEligibleb d external); fold (assembleFlops d external).
  destruct (routeAEligibleb _ _ _ _); [|reflexivity].
  destruct (external (rootInstance d)); auto.
  rewrite E, andb_false_r. reflexivity.
Qed.

Theorem initialCycle_checks d clocks external inputs flops state :
  initialCycle d clocks external inputs flops = Done state ->
  external (rootInstance d) = None /\
  localCheck d (rootInstance d) (inputKeyb d clocks (rootInstance d)) inputs = true /\
  noChildren inputs = true /\ disjointValues inputs flops = true /\
  exists assembled,
    assembleFlops d external (List.length (instance_table d)) (rootInstance d) flops = Done assembled /\
    state = save assembled (Build_Env
      (overlayValues (variables assembled) (variables inputs)) (PositiveMap.empty Value)).
Proof.
  unfold initialCycle; cbn zeta.
  fold (routeAEligibleb d external); fold (assembleFlops d external).
  destruct (routeAEligibleb _ _ _ _); [|discriminate].
  destruct (external (rootInstance d)); [discriminate|].
  destruct (_ && _ && _) eqn:C; [|discriminate].
  apply andb_true_iff in C as [C D]. apply andb_true_iff in C as [A B].
  destruct (assembleFlops _ _ _ _ _) as [assembled| | | |] eqn:E; try discriminate.
  intros [= <-]. repeat split; auto. now exists assembled.
Qed.

Theorem initialCycle_values d clocks external inputs flops state k :
  initialCycle d clocks external inputs flops = Done state ->
  exists assembled,
    assembleFlops d external (List.length (instance_table d)) (rootInstance d) flops = Done assembled /\
    PositiveMap.find k (variables state) =
      match PositiveMap.find k (variables inputs) with
      | Some v => Some v | None => PositiveMap.find k (variables assembled) end.
Proof.
  intro H. apply initialCycle_checks in H as [_ [_ [_ [_ [a [A ->]]]]]].
  exists a. split; [exact A|]. destruct a. apply overlayValues_find.
Qed.

Theorem assembleFlops_opaque d external n i old valid :
  external i = Some valid ->
  assembleFlops d external n i old = if valid old then Done old else Invalid.
Proof. intro E. destruct n; cbn [assembleFlops assembleFlopsWith]; now rewrite E. Qed.

Lemma checked_flops_env d i m :
  localCheck d i (flopsKeyb d i) m = true -> EnvFits d i (enter m).
Proof.
  intros C [s|s] v V.
  - change (PositiveMap.find (symbolKey s) (variables m) = Some v) in V.
    destruct (localCheck_present _ _ _ _ _ _ C V) as [A [decl [l [D [L F]]]]].
    assert (K : symbolOfKey (symbolKey s) = s).
    { apply symbolKey_inj. apply symbolOfKey_inverse. }
    rewrite K in D, A. apply flopsKeyb_sound in A.
    destruct A as [_ [_ [decl' [D' [O [T R]]]]]].
    assert (decl = decl') by congruence. subst decl'.
    exists l. split; [|exact F]. exists s, decl. split; [exact D|].
    split; [|exact L]. unfold slotOf. rewrite O.
    destruct R as [R|R]; rewrite R; destruct (instance_id_eq_dec _ _); congruence.
  - change (PositiveMap.find (symbolKey s) (PositiveMap.empty Value) = Some v) in V.
    rewrite PositiveMap.gempty in V. discriminate.
Qed.

(* Lift a successful traversal to the complete child skeleton. No uniqueness
   premise is needed: repeated selected IDs run the same deterministic f. *)
Lemma collect_tree_boundary ids (f : InstanceId -> Result HMap) pairs :
  collect (fun j => take t <- f j; Done (j,t)) ids = Done pairs ->
  let m := fold_right (fun jt m => install m (fst jt) (snd jt)) emptyTree pairs in
  enter m = emptyEnv /\
  (forall j, In j ids <-> exists t, child m j = Some t) /\
  (forall j t, child m j = Some t -> f j = Done t).
Proof.
  revert pairs. induction ids as [|j ids IH]; intros pairs; cbn [collect].
  - intros [= <-]. split; [reflexivity|]. split.
    + intro k. split; [contradiction|intros [t T]; rewrite child_empty in T; discriminate].
    + intros k t. rewrite child_empty. discriminate.
  - destruct (f j) as [t| | | |] eqn:T; try discriminate.
    cbn. destruct (collect (fun j => take t <- f j; Done (j,t)) ids)
      as [ts| | | |] eqn:Ts; try discriminate.
    intros [= <-]. destruct (IH ts eq_refl) as [A [C H]]. cbn [fold_right fst snd].
    rewrite enter_install. split; [exact A|]. split.
    + intro k. cbn [In]. destruct (instance_id_eq_dec j k) as [<-|D].
      * split; [intro; exists t; apply child_install|auto].
      * setoid_rewrite (sibling _ j k t D). rewrite <- C. tauto.
    + intros k u. destruct (instance_id_eq_dec j k) as [<-|D].
      * rewrite child_install. intros [= <-]. exact T.
      * rewrite sibling by assumption. apply H.
Qed.

Theorem assembleFlops_sound d external n i old m :
  assembleFlops d (checkedRecognizers external) n i old = Done m ->
  FlopsFit d (checkedStates external) i m.
Proof.
  revert i old m. induction n as [|n IH]; intros i old m;
    cbn [assembleFlops assembleFlopsWith]; unfold checkedRecognizers at 1;
    destruct (external i) as [valid|] eqn:B; cbn [option_map].
  - destruct (check_state valid old) eqn:V; [|discriminate]. intros [= <-].
    split; [eapply FitsOpaque|eapply FlopsOpaque];
      try (unfold checkedStates; rewrite B; reflexivity);
      exact (check_state_sound valid old V).
  - discriminate.
  - destruct (check_state valid old) eqn:V; [|discriminate]. intros [= <-].
    split; [eapply FitsOpaque|eapply FlopsOpaque];
      try (unfold checkedStates; rewrite B; reflexivity);
      exact (check_state_sound valid old V).
  - destruct (entry d i) as [e|] eqn:E; [|discriminate].
    destruct (_ && _) eqn:C; [|discriminate].
    apply andb_true_iff in C as [C Allowed].
    set (f := fun j => match checkedRecognizers external j with
      | Some _ => match child old j with
        | None => Invalid
        | Some h => assembleFlops d (checkedRecognizers external) n j h end
      | None => assembleFlops d (checkedRecognizers external) n j
          (match child old j with Some t => t | None => emptyTree end)
      end).
    change ((take children <- collect (fun j => take t <- f j; Done (j,t)) (selected_children e);
      Done (fold_right (fun jt m => install m (fst jt) (snd jt))
        (Node (variables old) (PositiveMap.empty HMap)) children)) = Done m ->
        FlopsFit d (checkedStates external) i m).
    destruct (collect _ _) as [ts| | | |] eqn:Ts; try discriminate.
    intros [= <-].
    pose proof (collect_tree_boundary _ _ _ Ts) as [A [Children Present]].
    assert (Rec : forall j t, child
      (fold_right (fun jt m => install m (fst jt) (snd jt)) emptyTree ts) j = Some t ->
      FlopsFit d (checkedStates external) j t).
    { intros j t T. apply Present in T. subst f.
      cbn beta in T. destruct (checkedRecognizers external j), (child old j); try discriminate;
        eapply IH; exact T. }
    assert (Shape : forall vs,
      fold_right (fun jt m => install m (fst jt) (snd jt))
        (Node vs (PositiveMap.empty HMap)) ts =
      save (fold_right (fun jt m => install m (fst jt) (snd jt)) emptyTree ts)
        (Build_Env vs (PositiveMap.empty Value))).
    { intro vs. clear A Children Present Rec Ts.
      induction ts as [|[j t] ts IHT]; cbn [fold_right fst snd]; [reflexivity|].
      rewrite IHT. destruct (fold_right
        (fun jt m => install m (fst jt) (snd jt)) emptyTree ts). reflexivity. }
    rewrite Shape.
    assert (Env : EnvFits d i (enter (save
      (fold_right (fun jt m => install m (fst jt) (snd jt)) emptyTree ts)
      (Build_Env (variables old) (PositiveMap.empty Value))))).
    { rewrite enter_save. exact (checked_flops_env d i old C). }
    assert (NoneAt : checkedStates external i = None) by (unfold checkedStates; now rewrite B).
    split.
    + eapply FitsInline; [exact NoneAt|exact E|exact Env| |].
      * intro j. setoid_rewrite child_save. apply Children.
      * intros j t T. rewrite child_save in T. exact (proj1 (Rec j t T)).
    + apply FlopsInline; [exact NoneAt| |].
      * intros k v V. apply (checked_flops_keys d i old C k v).
        destruct (fold_right (fun jt m => install m (fst jt) (snd jt)) emptyTree ts).
        exact V.
      * intros j t T. rewrite child_save in T. split.
        -- exists e. split; [exact E|]. apply Children. eauto.
        -- exact (proj2 (Rec j t T)).
Qed.

Theorem initialCycle_routeA d clocks external inputs flops state :
  initialCycle d clocks external inputs flops = Done state ->
  RouteAEligible d external (rootInstance d).
Proof.
  unfold initialCycle; cbn zeta.
  fold (routeAEligibleb d external); fold (assembleFlops d external).
  destruct (routeAEligibleb _ _ _ _) eqn:E; [|discriminate].
  intro. now apply (routeAEligibleb_sound _ _ _ _ E).
Qed.

Lemma overlay_env_fits d i a inputs :
  EnvFits d i (enter a) -> EnvFits d i (enter inputs) ->
  EnvFits d i (Build_Env (overlayValues (variables a) (variables inputs))
    (PositiveMap.empty Value)).
Proof.
  intros A I [s|s] v V.
  - change (PositiveMap.find (symbolKey s)
      (overlayValues (variables a) (variables inputs)) = Some v) in V.
    rewrite overlayValues_find in V.
    destruct (PositiveMap.find (symbolKey s) (variables inputs)) eqn:E.
    + inversion V; subst. exact (I (InstanceSlot s) v E).
    + exact (A (InstanceSlot s) v V).
  - change (PositiveMap.find (symbolKey s) (PositiveMap.empty Value) = Some v) in V.
    rewrite PositiveMap.gempty in V. discriminate.
Qed.

Theorem initialCycle_sound d clocks external inputs flops state :
  initialCycle d clocks (checkedRecognizers external) inputs flops = Done state ->
  CycleStateFit d clocks (checkedStates external) inputs state /\
  TreeFitsEtrs d (checkedStates external) (rootInstance d) state.
Proof.
  intro H. apply initialCycle_checks in H as [B [I [N [D [a [A S]]]]]].
  pose proof (checked_inputs_fit _ _ _ I N) as IFit.
  pose proof (assembleFlops_sound _ _ _ _ _ _ A) as FFit.
  split.
  - split; [exact IFit|]. exists a. auto.
  - destruct FFit as [T K]. inversion T as [valid E V|E e Entry Env Children Sub]; subst.
    + unfold checkedRecognizers in B. unfold checkedStates in E.
      destruct (external (rootInstance d)); discriminate.
    + eapply FitsInline; [exact E|exact Entry| | |].
      * rewrite enter_save. apply overlay_env_fits; [exact Env|exact (proj1 IFit)].
      * intro j. rewrite child_save. apply Children.
      * intros j t C. rewrite child_save in C. exact (Sub j t C).
Qed.
