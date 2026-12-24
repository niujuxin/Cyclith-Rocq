From Stdlib Require Import List ListDec Bool Arith FMapPositive Sorting.Permutation.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Exec.Operands.
Require Import Cyclith.Activation.Exec.Eval.
Require Import Cyclith.Activation.Exec.Address.
Require Import Cyclith.Activation.Exec.Deposit.
Require Import Cyclith.Activation.Exec.Value.
Require Import Cyclith.Activation.Exec.SzBits.
Require Import Cyclith.Activation.Spec.Address.
Require Import Cyclith.Activation.Spec.Deposit.
Require Import Cyclith.Activation.Spec.Statement.
Require Import Cyclith.Activation.Spec.Operands.
Require Import Cyclith.Check.Core.Layout.
Require Import Cyclith.Runtime.Comb.CombSettling.
Require Export Cyclith.Runtime.Comb.EffectTypes.
Require Export Cyclith.Runtime.Comb.ScopedEffects.
Require Import Cyclith.Runtime.Comb.CombCanonical.
Require Import Cyclith.Check.Clock.
Require Import Cyclith.Activation.Exec.Output.
Require Import Cyclith.Activation.Exec.Statement.
Require Import Cyclith.Activation.Proofs.Statement.
Require Import Cyclith.Activation.Proofs.Address.
Import ListNotations.

Record LocatedDriver := {
  driver_path : list InstanceId; driver_body : CombDriver
}.
Definition combProcess p := match process_keyword p with
  | AlwaysComb | AlwaysImplicitStar | AlwaysImplicitParenStar => true
  | _ => false end.
Definition associationDriver d clocks parent a :=
  match table_lookup port_id_eq_dec (associated_port a) (port_table d) with
  | None => []
  | Some p => let child := port_owner p in
      match port_direction p, association_binding a with
      | PortInput, (InputValue _ | InputDefault _) =>
          if memberb symbol_id_eq_dec (port_internal p) clocks then []
          else [InputDriver parent child (associated_port a) (association_binding a)]
      | PortOutput, OutputValue _ _ =>
          [OutputDriver parent child (associated_port a) (association_binding a)]
      | _, _ => [] end
  end.
Fixpoint distinctSymbols ids := match ids with
  | [] => true
  | i::rest => negb (memberb symbol_id_eq_dec i rest) && distinctSymbols rest end.
Definition uniqueInputTargets d :=
  let ids := flat_map (fun row => let p := snd (fst row) in
    match port_direction p, snd row with
    | PortInput, (InputValue _ | InputDefault _) => [port_internal p]
    | _,_ => [] end) (connections d) in
  distinctSymbols ids.
(* StaticValid proves exclusivity between distinct driver entities, but does
   not prove that two distinct input-port rows have distinct storage IDs.
   This executable predicate is the additional runtime admission condition. *)
Definition activePortBinding d a :=
  match table_lookup port_id_eq_dec (associated_port a) (port_table d) with
  | Some p => match port_direction p, association_binding a with
    | PortInput, (InputValue _ | InputDefault _) => true
    | PortOutput, OutputValue _ _ => true
    | _, _ => false end
  | None => false end.
Definition uniqueActivePortInternals d :=
  let ids := flat_map (fun row => flat_map (fun a =>
    if activePortBinding d a then
      match table_lookup port_id_eq_dec (associated_port a) (port_table d) with
      | Some p => [port_internal p] | None => [] end
    else []) (associations (snd row))) (instance_table d) in
  distinctSymbols ids.
Fixpoint enumerateAt d clocks (external : InstanceId -> bool) fuel path owner
    : list LocatedDriver :=
  match fuel with
  | O => []
  | S n => match entry d owner with
    | None => []
    | Some e =>
      map (fun b => {| driver_path := path; driver_body := b |})
        (flat_map (fun item => match item with
          | ContinuousItem c => [ContinuousDriver owner c]
          | ProcessItem id => match table_lookup process_id_eq_dec id (process_table d) with
            | Some p => if combProcess p then [ProcessDriver id] else []
            | None => [] end
          | _ => [] end) (instance_items e)) ++
      flat_map (fun j => if external j then
        [{| driver_path := path; driver_body := ExternalDriver owner j |}]
        else
          map (fun b => {| driver_path := path; driver_body := b |})
            (match entry d j with Some sub =>
               flat_map (associationDriver d clocks owner) (associations sub)
             | None => [] end) ++
          enumerateAt d clocks external n (path ++ [j]) j)
        (selected_children e)
    end end.
Definition enumerateDrivers d clocks external :=
  enumerateAt d clocks external (List.length (instance_table d)) []
    (ne_head (design_roots d)).
Definition expressionRunner d owner height := statementBody (runStmt d owner height).
Definition captureContinuous d owner height env c :=
  take a <- resolveTarget d owner (expressionRunner d owner height) env (continuous_target c);
  take v <- runExpr d owner (expressionRunner d owner height) env (continuous_value c);
  take ignored <- store env a v; Done (a,v).
(* Static spans use declaration-order aggregate offsets. Only owned lanes
   are exported, never the process's saved snapshot. *)
Definition spanPiece (span : Span) (base : N) (lv : list nat * SzBits) :=
  let x := snd lv in
  let lo := N.max base (low span) in
  let hi := N.min (base + N.pos (szWidth x)) (high span) in
  if N.ltb lo hi then
    let width := N.succ_pos (hi-lo-1) in
    match sliceBits (Z.of_N (lo-base)) width (szValue x) with
    | None => []
    | Some y => [(fst lv,Z.of_N (lo-base),Build_SzBits width y)] end
  else [].
Fixpoint spanPieces span base (ls : list (list nat * SzBits)) := match ls with
  | [] => []
  | lv :: rest => spanPiece span base lv ++
      spanPieces span (base + N.pos (szWidth (snd lv)))%N rest end.
Fixpoint addressPath (a : Address) (l : Layout) path := match path,l with
  | [], _ => Some a
  | j :: rest, Unpacked _ sub => addressPath (Within sub a (ElementAt j)) sub rest
  | _, _ => None end.
Definition pieceWrite path l k (p : list nat * Z * SzBits) :=
  take a <- require (addressPath (RootAt l (InstanceSlot k)) l (fst (fst p)));
  take sub <- require (layoutAt (fst (fst p)) l);
  match sub with
  | Packed packed =>
      let slice := Packed (Build_PackedInfo (szWidth (snd p)) Unsigned DeclaredTwoState) in
      Done (scoped path (Within slice a (Lanes (snd (fst p)) (szWidth (snd p)))) (VBits (snd p)))
  | _ => Invalid end.
Definition extractSpan d path env span : Result CombEffect :=
  let k := storage span in
  take decl <- require (table_lookup symbol_id_eq_dec k (symbol_table d));
  take l <- require (shapeOf d (symbol_type decl));
  match lookup env (InstanceSlot k) with
  | None => Done []
  | Some v =>
    if N.eqb (low span) 0 && N.eqb (high span) (sizeOf l) then
      Done [scoped path (RootAt l (InstanceSlot k)) v]
    else collect (pieceWrite path l k) (spanPieces span 0 (leaves l [] v)) end.
Definition wholeSymbolSpan d span :=
  match table_lookup symbol_id_eq_dec (storage span) (symbol_table d) with
  | None => false
  | Some decl => match shapeOf d (symbol_type decl) with
    | None => false
    | Some l => N.eqb (low span) 0 && N.eqb (high span) (sizeOf l)
    end end.
Definition span_dec (a b : Span) : {a = b} + {a <> b}.
Proof. decide equality; [apply N.eq_dec | apply N.eq_dec | apply symbol_id_eq_dec]. Defined.
Definition normalizedSpans d spans :=
  filter (fun s => negb (existsb (fun w =>
    (if symbol_id_eq_dec (storage w) (storage s) then true else false) &&
      wholeSymbolSpan d w) spans)) spans ++
  nodup span_dec (filter (wholeSymbolSpan d) spans).
Lemma normalizedSpans_in d spans s :
  In s (normalizedSpans d spans) -> In s spans.
Proof.
  unfold normalizedSpans. rewrite in_app_iff. intros [I|I].
  - now apply filter_In in I as [I _].
  - apply nodup_In in I. now apply filter_In in I as [I _].
Qed.
Definition processEffect d path height p node :=
  take result <- activate d height p (enter node);
  match result with
  | (FellThrough env, []) =>
      take patches <- collect (extractSpan d path env) (normalizedSpans d (bodyWrites d false p));
      Done (concat patches)
  | _ => Invalid end.
Definition runDriver d height
    (external : nat -> InstanceId -> InstanceId -> list InstanceId -> HMap -> Result CombEffect)
    driver snapshot : Result CombEffect :=
  let path := driver_path driver in
  take node <- require (descend path snapshot);
  match driver_body driver with
  | ContinuousDriver owner c =>
      take w <- captureContinuous d owner height (enter node) c;
      Done [scoped path (fst w) (snd w)]
  | ProcessDriver id =>
      take p <- require (table_lookup process_id_eq_dec id (process_table d));
      processEffect d path height p node
  | InputDriver parent child id binding =>
      take p <- require (table_lookup port_id_eq_dec id (port_table d));
      take l <- require (shapeOf d (port_type p));
      take value <- (match binding with
        | InputValue x => runExpr d parent (expressionRunner d parent height) (enter node) x
        | InputDefault x => take sub <- require (HMap.child node child);
            runExpr d child (expressionRunner d child height) (enter sub) x
        | _ => Invalid end);
      take v <- checked l value;
      Done [scoped (path ++ [child]) (RootAt l (InstanceSlot (port_internal p))) v]
  | OutputDriver parent child id binding =>
      take p <- require (table_lookup port_id_eq_dec id (port_table d));
      take sub <- require (HMap.child node child);
      take value <- fetch (lookup (enter sub) (InstanceSlot (port_internal p)));
      take w <- captureOutput d parent (expressionRunner d parent height) (enter node) binding value;
      match w with
      | Some (a,v) => take ignored <- store (enter node) a v; Done [scoped path a v]
      | None => Done [] end
  | ExternalDriver parent child => external height parent child path snapshot end.
Lemma activate_completes d height p node env :
  activate d height p (enter node) = Done (FellThrough env,[]) ->
  FiniteExecution d (process_owner p) (process_body p)
    (freshFrame (enter node)) (FellThrough env) [].
Proof. intro H. exists height. now apply statement_exact. Qed.

Definition successfulEffects := @effects CombEffect.
Definition deferredEffects := @pending CombEffect.
Definition finishConcreteRound snapshot (rs : list (Result CombEffect)) :=
  finishEffects mergeEffects snapshot rs.
Definition concreteRound d clocks selected external height snapshot :=
  finishConcreteRound snapshot
    (map (fun driver => runDriver d height external driver snapshot)
      (enumerateDrivers d clocks selected)).
Lemma finishConcreteRound_invalid snapshot rs :
  mergeEffects snapshot (successfulEffects rs) = Invalid ->
  finishConcreteRound snapshot rs = Invalid.
Proof.
  intro M. unfold finishConcreteRound, finishEffects.
  change (mergeEffects snapshot (effects rs) = Invalid) in M.
  rewrite M. cbn [hardRank].
  rewrite Nat.max_r; [reflexivity|apply hardErrors_bound].
Qed.
Theorem finishConcreteRound_permutation snapshot xs ys :
  Permutation xs ys ->
  finishConcreteRound snapshot xs = finishConcreteRound snapshot ys.
Proof.
  intro P. unfold finishConcreteRound, finishEffects.
  rewrite (hardErrors_permutation _ _ _ P).
  rewrite (pending_permutation _ _ P).
  rewrite (mergeEffects_permutation _ _ _ (effects_permutation _ _ P)). reflexivity.
Qed.

Corollary finishConcreteRound_error_permutation snapshot xs ys :
  Permutation xs ys ->
  hardRank (finishConcreteRound snapshot xs) = hardRank (finishConcreteRound snapshot ys).
Proof. intro P. now rewrite (finishConcreteRound_permutation _ _ _ P). Qed.

Theorem concreteRound_permutation d clocks selected external height snapshot order :
  Permutation (enumerateDrivers d clocks selected) order ->
  concreteRound d clocks selected external height snapshot =
  finishConcreteRound snapshot
    (map (fun driver => runDriver d height external driver snapshot) order).
Proof. intro P. apply finishConcreteRound_permutation, Permutation_map, P. Qed.

(* State API boundary: initialCycle supplies initial; equality and output
   coverage may use the state layer's canonical representation. This does
   not reinterpret opaque child IDs or infer a clock domain from data. *)
Definition settleConcreteFrom d clocks selected external
    (equal : HMap -> HMap -> bool) (outputs : HMap -> bool) n height snapshot :=
  settleLoop (concreteRound d clocks selected external height) equal outputs n snapshot.
Definition settleConcrete d clocks selected external equal outputs n height
    (initial : Result HMap) :=
  take snapshot <- initial;
  settleConcreteFrom d clocks selected external equal outputs n height snapshot.

Fixpoint valueEqual a b := match a,b with
  | VBits x,VBits y => szEqb x y
  | VArray xs,VArray ys =>
      (fix all xs ys := match xs,ys with
       | [],[] => true
       | x::xx,y::yy => valueEqual x y && all xx yy
       | _,_ => false end) xs ys
  | _,_ => false end.
Fixpoint snapshotEqual (a b : HMap) : bool :=
  let 'Node av ac := a in let 'Node bv bc := b in
  PositiveMap.equal valueEqual av bv &&
  ((fix all (xs : PositiveMap.tree HMap) (ys : PositiveMap.tree HMap) :=
    match xs,ys with
    | PositiveMap.Leaf _,PositiveMap.Leaf _ => true
    | PositiveMap.Node xl xv xr,PositiveMap.Node yl yv yr =>
        all xl yl &&
        (match xv,yv with
         | None,None => true
         | Some x,Some y => snapshotEqual x y
         | _,_ => false end) && all xr yr
    | _,_ => false end) ac bc).
Definition outputsBound d snapshot := forallb (fun row => let p := snd row in
  if instance_id_eq_dec (port_owner p) (ne_head (design_roots d)) then
    match port_direction p with
    | PortInput => true
    | PortOutput => match lookup (enter snapshot) (InstanceSlot (port_internal p)) with
      | None => false | Some v => match shapeOf d (port_type p) with
        | None => false | Some l => conforms l v end end end
  else true) (port_table d).
(* Structural equality is separate from snapshotEqual: PositiveMap.equal
   deliberately ignores empty internal nodes and is not Leibniz equality. *)
Scheme tree_rect := Induction for PositiveMap.tree Sort Type.
Fixpoint treeDecision {A} (compare : forall x y : A, {x = y} + {x <> y})
    (a b : PositiveMap.tree A) : {a = b} + {a <> b}.
Proof. decide equality; apply option_eq_dec; exact compare. Defined.
Fixpoint snapshotDecision (a b : HMap) : {a = b} + {a <> b}.
Proof.
  decide equality; apply treeDecision; [exact snapshotDecision|exact valueDecision].
Defined.
Definition snapshotIdentical a b := if snapshotDecision a b then true else false.
Lemma snapshotIdentical_spec a b : snapshotIdentical a b = true <-> a = b.
Proof. unfold snapshotIdentical. destruct (snapshotDecision a b); intuition discriminate. Qed.

Lemma merge_overlap_invalid snapshot es : disjointEffects es = false ->
  mergeEffects snapshot es = Invalid.
Proof.
  intro E. unfold mergeEffects.
  rewrite <- (disjointEffects_permutation _ _ (canonicalEffects_permutation es)).
  now rewrite E.
Qed.
Lemma merge_write_invalid snapshot es :
  In Invalid (map (applyWrite snapshot) (concat es)) ->
  mergeEffects snapshot es = Invalid.
Proof.
  intro I. unfold mergeEffects. destruct (disjointEffects (canonicalEffects es)); [|reflexivity].
  assert (P : Permutation (map (applyWrite snapshot) (concat es))
    (map (applyWrite snapshot) (concat (canonicalEffects es)))).
  { apply Permutation_map, Permutation_flat_map, canonicalEffects_permutation. }
  apply (Permutation_in _ P) in I. now rewrite (hardErrors_invalid _ _ I).
Qed.
Lemma writesApart_sound a b xs ys :
  write_path a = write_path b -> writeSegments a = Done xs ->
  writeSegments b = Done ys -> writesApart a b = true ->
  forall x y, In x xs -> In y ys -> Apart x y.
Proof.
  intros P X Y. unfold writesApart. rewrite P.
  destruct (list_eq_dec instance_id_eq_dec (write_path b) (write_path b));
    [|contradiction]. rewrite X,Y.
  intros H x y I J. apply forallb_forall with (x:=x) in H; [|exact I].
  apply forallb_forall with (x:=y) in H; [|exact J]. now apply apart_exact in H.
Qed.
Lemma zero_budget_exhausted d clocks selected external equal outputs height snapshot :
  settleConcreteFrom d clocks selected external equal outputs 0 height snapshot = Exhausted.
Proof. reflexivity. Qed.
Lemma external_suppresses_subtree d clocks external n path owner e j :
  entry d owner = Some e -> selected_children e = [j] -> external j = true ->
  exists local, enumerateAt d clocks external (S n) path owner =
    local ++ [{| driver_path := path; driver_body := ExternalDriver owner j |}].
Proof.
  intros E C X. cbn [enumerateAt]. rewrite E, C. cbn [flat_map]. rewrite X.
  rewrite app_nil_r. eexists; reflexivity.
Qed.

(* This relation records an actual finite native runner observation. It does
   not claim height independence or a full unbounded driver specification. *)
Definition DriverObservation d external driver snapshot result :=
  exists height, runDriver d height external driver snapshot = result.
Definition concreteRuntime d clocks selected external etrs initial
    : EffectRuntime.Runtime CombEffect :=
  {| runtime_driver := LocatedDriver;
     runtime_design := d; runtime_etrs := etrs;
     runtime_drivers := enumerateDrivers d clocks selected;
      runtime_initial := if uniqueInputTargets d && uniqueActivePortInternals d
        then initial else Invalid;
     runtime_run := fun height driver snapshot => runDriver d height external driver snapshot;
     runtime_observes := DriverObservation d external;
     runtime_run_sound := fun height driver snapshot result E => ex_intro _ height E;
     runtime_merge := mergeEffects;
     runtime_equal := snapshotIdentical;
     runtime_equal_spec := snapshotIdentical_spec;
     runtime_outputs_bound := outputsBound d |}.

Lemma concreteRuntime_round d clocks selected external etrs initial height snapshot :
  singleRound (concreteRuntime d clocks selected external etrs initial) height snapshot =
  concreteRound d clocks selected external height snapshot.
Proof. reflexivity. Qed.

Theorem concreteRuntime_settle_sound d clocks selected external etrs initial n height settled :
  settle (concreteRuntime d clocks selected external etrs initial) n height = Done settled ->
  CombSettled (concreteRuntime d clocks selected external etrs initial) settled.
Proof. apply settle_sound. Qed.

Lemma concreteRuntime_settle_equation d clocks selected external etrs initial n height :
  settle (concreteRuntime d clocks selected external etrs initial) n height =
  settleConcrete d clocks selected external snapshotIdentical (outputsBound d) n height
    (if uniqueInputTargets d && uniqueActivePortInternals d then initial else Invalid).
Proof. reflexivity. Qed.

Definition runConcrete d clocks selected external n height initial :=
  settle (concreteRuntime d clocks selected external (fun _ => None) initial) n height.

Theorem runConcrete_runtime_equivalent d clocks selected external etrs initial n height :
  runConcrete d clocks selected external n height initial =
  settle (concreteRuntime d clocks selected external etrs initial) n height.
Proof. reflexivity. Qed.

Lemma runConcrete_entry_equivalent d clocks selected external initial n height :
  runConcrete d clocks selected external n height initial =
  if uniqueInputTargets d && uniqueActivePortInternals d then
    settleConcrete d clocks selected external snapshotIdentical (outputsBound d) n height initial
  else Invalid.
Proof.
  unfold runConcrete. rewrite concreteRuntime_settle_equation.
  destruct (uniqueInputTargets d), (uniqueActivePortInternals d); reflexivity.
Qed.

Lemma runConcrete_rejects_duplicate_active_port_internal d clocks selected external
    n height initial :
  uniqueInputTargets d = true -> uniqueActivePortInternals d = false ->
  runConcrete d clocks selected external n height initial = Invalid.
Proof. intros I P. rewrite runConcrete_entry_equivalent, I, P. reflexivity. Qed.
