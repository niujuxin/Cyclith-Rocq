From Stdlib Require Import List ListDec Bool Arith FMapPositive Sorting.Permutation.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Exec.Operands.
Require Import Cyclith.Activation.Exec.Value.
Require Import Cyclith.Activation.Exec.SzBits.
Require Import Cyclith.Activation.Spec.Address.
Require Import Cyclith.Activation.Spec.Deposit.
Require Import Cyclith.Activation.Spec.Operands.
Require Import Cyclith.Check.Core.Layout.
Require Import Cyclith.Runtime.Comb.CombSettling.
Require Export Cyclith.Runtime.Comb.EffectTypes.
Require Export Cyclith.Runtime.Comb.ScopedEffects.
Require Import Cyclith.Runtime.Comb.CombCanonical.
Require Import Cyclith.Check.Clock.
Require Import Cyclith.Activation.Proofs.RegionLaws.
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
Fixpoint distinctSymbolsGo (seen : PositiveMap.t unit) (ids : list SymbolId) : bool :=
  match ids with
  | [] => true
  | i :: rest =>
      let k := symbolKey i in
      match PositiveMap.find k seen with
      | Some _ => false
      | None => distinctSymbolsGo (PositiveMap.add k tt seen) rest
      end
  end.
Definition distinctSymbolsFast (ids : list SymbolId) : bool :=
  distinctSymbolsGo (PositiveMap.empty unit) ids.
Lemma distinctSymbolsGo_spec seen ids :
  distinctSymbolsGo seen ids =
  forallb (fun i => match PositiveMap.find (symbolKey i) seen with
    | None => true | Some _ => false end) ids && distinctSymbols ids.
Proof.
  revert seen. induction ids as [|i rest IH]; intro seen; cbn; [reflexivity|].
  destruct (PositiveMap.find (symbolKey i) seen) eqn:F; [reflexivity|].
  rewrite IH. cbn [andb].
  assert (EqRest :
    forallb (fun j => match PositiveMap.find (symbolKey j) (PositiveMap.add (symbolKey i) tt seen) with
      | None => true | Some _ => false end) rest =
    forallb (fun j => match PositiveMap.find (symbolKey j) seen with
      | None => true | Some _ => false end) rest &&
    negb (memberb symbol_id_eq_dec i rest)).
  { clear IH. induction rest as [|j rr IHr]; cbn; [reflexivity|].
    destruct (symbol_id_eq_dec i j) as [->|D].
    - rewrite PositiveMap.gss.
      assert (M : memberb symbol_id_eq_dec j (j :: rr) = true)
        by (unfold memberb; destruct (in_dec symbol_id_eq_dec j (j :: rr)); [reflexivity | exfalso; apply n; now left]).
      rewrite M. cbn. symmetry; apply Bool.andb_false_r.
    - rewrite PositiveMap.gso by (intro E; apply D; destruct i, j; cbn in E; f_equal; apply (f_equal Pos.pred_N) in E; now rewrite !N.pos_pred_succ in E).
      assert (M : memberb symbol_id_eq_dec i (j :: rr) = memberb symbol_id_eq_dec i rr).
      { unfold memberb. destruct (in_dec symbol_id_eq_dec i (j :: rr));
          destruct (in_dec symbol_id_eq_dec i rr); try reflexivity;
          exfalso; cbn in *; intuition congruence. }
      rewrite M, IHr.
      destruct (PositiveMap.find (symbolKey j) seen),
        (forallb _ rr), (memberb symbol_id_eq_dec i rr); reflexivity. }
  rewrite EqRest.
  symmetry; apply Bool.andb_assoc.
Qed.
Lemma distinctSymbolsFast_eq ids : distinctSymbolsFast ids = distinctSymbols ids.
Proof.
  unfold distinctSymbolsFast. rewrite distinctSymbolsGo_spec.
  assert (H : forallb (fun i => match PositiveMap.find (symbolKey i) (PositiveMap.empty unit) with
    | None => true | Some _ => false end) ids = true).
  { induction ids; cbn; [reflexivity | rewrite PositiveMap.gempty; exact IHids]. }
  now rewrite H.
Qed.
Definition uniqueInputTargets d :=
  let ids := flat_map (fun row => let p := snd (fst row) in
    match port_direction p, snd row with
    | PortInput, (InputValue _ | InputDefault _) => [port_internal p]
    | _,_ => [] end) (connections d) in
  distinctSymbols ids.
Definition uniqueInputTargetsFast d :=
  let ids := flat_map (fun row => let p := snd (fst row) in
    match port_direction p, snd row with
    | PortInput, (InputValue _ | InputDefault _) => [port_internal p]
    | _,_ => [] end) (connections d) in
  distinctSymbolsFast ids.
Lemma uniqueInputTargetsFast_eq d : uniqueInputTargetsFast d = uniqueInputTargets d.
Proof. apply distinctSymbolsFast_eq. Qed.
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
Definition uniqueActivePortInternalsFast d :=
  let ids := flat_map (fun row => flat_map (fun a =>
    if activePortBinding d a then
      match table_lookup port_id_eq_dec (associated_port a) (port_table d) with
      | Some p => [port_internal p] | None => [] end
    else []) (associations (snd row))) (instance_table d) in
  distinctSymbolsFast ids.
Lemma uniqueActivePortInternalsFast_eq d :
  uniqueActivePortInternalsFast d = uniqueActivePortInternals d.
Proof. apply distinctSymbolsFast_eq. Qed.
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

Definition successfulEffects := @effects CombEffect.
Definition deferredEffects := @pending CombEffect.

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
   deliberately ignores empty internal nodes and is not Leibniz equality.
   Use pure bool structural equality (no Type-level sumbool allocations). *)
Scheme tree_rect := Induction for PositiveMap.tree Sort Type.
Fixpoint treeDecision {A} (compare : forall x y : A, {x = y} + {x <> y})
    (a b : PositiveMap.tree A) : {a = b} + {a <> b}.
Proof. decide equality; apply option_eq_dec; exact compare. Defined.
Fixpoint snapshotDecision (a b : HMap) : {a = b} + {a <> b}.
Proof.
  decide equality; apply treeDecision; [exact snapshotDecision|exact valueDecision].
Defined.
Definition szIdentical (a b : SzBits) : bool :=
  Pos.eqb (szWidth a) (szWidth b) && Z.eqb (Zmod.unsigned (szValue a)) (Zmod.unsigned (szValue b)).
Lemma szIdentical_spec a b : szIdentical a b = true <-> a = b.
Proof.
  destruct a as [wa va], b as [wb vb]; unfold szIdentical; cbn.
  rewrite andb_true_iff, Pos.eqb_eq, Z.eqb_eq. split.
  - intros [W V]. cbn in W, V. subst wb. apply Zmod.unsigned_inj in V. now subst.
  - intro E. split; [exact (f_equal szWidth E) | exact (f_equal (fun x => Zmod.unsigned (szValue x)) E)].
Qed.
Fixpoint valueIdentical (a b : Value) : bool :=
  match a, b with
  | VBits x, VBits y => szIdentical x y
  | VArray xs, VArray ys =>
      (fix go xs ys :=
        match xs, ys with
        | [], [] => true
        | x :: xr, y :: yr => valueIdentical x y && go xr yr
        | _, _ => false
        end) xs ys
  | _, _ => false
  end.
Lemma valueIdentical_spec a b : valueIdentical a b = true <-> a = b.
Proof.
  revert a b. fix IH 1. intros [x|xs] [y|ys]; cbn [valueIdentical];
    try (split; discriminate).
  - rewrite szIdentical_spec. split; congruence.
  - revert ys. induction xs as [|x xr IHL]; intros [|y yr]; cbn;
      try (split; discriminate); [tauto|].
    rewrite andb_true_iff, (IH x y). split.
    + intros [-> R]. apply (proj1 (IHL yr)) in R. injection R as ->. reflexivity.
    + injection 1 as -> E. split; [reflexivity | apply (proj2 (IHL yr)); now f_equal].
Qed.
Fixpoint treeIdentical {A} (eqb : A -> A -> bool) (a b : PositiveMap.tree A) : bool :=
  match a, b with
  | PositiveMap.Leaf _, PositiveMap.Leaf _ => true
  | PositiveMap.Node al av ar, PositiveMap.Node bl bv br =>
      treeIdentical eqb al bl &&
      (match av, bv with
       | None, None => true
       | Some x, Some y => eqb x y
       | _, _ => false
       end) &&
      treeIdentical eqb ar br
  | _, _ => false
  end.
Lemma treeIdentical_spec {A} (eqb : A -> A -> bool)
    (H : forall x y, eqb x y = true <-> x = y) (a b : PositiveMap.tree A) :
  treeIdentical eqb a b = true <-> a = b.
Proof.
  revert b. induction a as [|al IHl av ar IHr]; destruct b as [|bl bv br];
    cbn [treeIdentical]; try (split; discriminate); [tauto|].
  rewrite !andb_true_iff, IHl, IHr.
  destruct av as [x|], bv as [y|]; try rewrite H.
  - split; [intros [[-> ->] ->]; reflexivity | injection 1; auto].
  - split; [intros [[_ F] _]; discriminate | discriminate].
  - split; [intros [[_ F] _]; discriminate | discriminate].
  - split; [intros [[-> _] ->]; reflexivity | injection 1; auto].
Qed.
Fixpoint snapshotIdentical (a b : HMap) : bool :=
  let 'Node av ac := a in
  let 'Node bv bc := b in
  treeIdentical valueIdentical av bv && treeIdentical snapshotIdentical ac bc.
Lemma snapshotIdentical_refl a : snapshotIdentical a a = true.
Proof.
  revert a. fix IH 1. intros [av ac]; cbn [snapshotIdentical].
  rewrite andb_true_iff. split.
  - apply (proj2 (treeIdentical_spec valueIdentical valueIdentical_spec av av)); reflexivity.
  - induction ac as [|al IHl aov ar IHr]; cbn [treeIdentical]; [reflexivity|].
    rewrite IHl, IHr. cbn [andb]. destruct aov as [t|]; [rewrite (IH t); reflexivity | reflexivity].
Qed.
Lemma snapshotIdentical_spec a b : snapshotIdentical a b = true <-> a = b.
Proof.
  split; [|intros ->; apply snapshotIdentical_refl].
  revert a b. fix IH 1. intros [av ac] [bv bc]; cbn [snapshotIdentical].
  rewrite andb_true_iff, (treeIdentical_spec valueIdentical valueIdentical_spec).
  intros [-> C]. f_equal.
  revert bc C. induction ac as [|al IHl aov ar IHr]; destruct bc as [|bl bov br];
    cbn [treeIdentical]; try discriminate; [reflexivity|].
  rewrite !andb_true_iff. intros [[L V] R].
  rewrite (IHl bl L), (IHr br R). f_equal.
  destruct aov as [t1|], bov as [t2|]; try discriminate; [f_equal; exact (IH t1 t2 V) | reflexivity].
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
Lemma external_suppresses_subtree d clocks external n path owner e j :
  entry d owner = Some e -> selected_children e = [j] -> external j = true ->
  exists local, enumerateAt d clocks external (S n) path owner =
    local ++ [{| driver_path := path; driver_body := ExternalDriver owner j |}].
Proof.
  intros E C X. cbn [enumerateAt]. rewrite E, C. cbn [flat_map]. rewrite X.
  rewrite app_nil_r. eexists; reflexivity.
Qed.
