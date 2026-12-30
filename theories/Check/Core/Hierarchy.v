Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Core.Tables.
Import ListNotations.

(* IEEE 1800-2023 §§23.3, 27: use the selected elaborated children, not
   module definitions or textual names. Reciprocal links alone allow a
   disconnected cycle. Both parent relations require finite paths. *)
Section Paths.
  Context {K V : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (rows : FiniteTable K V) (parent : V -> option K).

  Inductive ReachesRoot (k : K) : Prop :=
  | AtRoot : forall v, In (k,v) rows -> parent v = None -> ReachesRoot k
  | ViaParent : forall v j, In (k,v) rows -> parent v = Some j ->
      ReachesRoot j -> ReachesRoot k.

  Fixpoint reachesb (fuel : nat) (k : K) : bool :=
    match fuel with
    | O => false
    | S n => match table_lookup dec k rows with
      | None => false
      | Some v => match parent v with None => true | Some j => reachesb n j end
      end
    end.

  Lemma reachesb_sound n k : reachesb n k = true -> ReachesRoot k.
  Proof.
    revert k. induction n as [|n IH]; intro k; [discriminate|].
    cbn [reachesb]. destruct (table_lookup dec k rows) as [v|] eqn:E; [|discriminate].
    apply lookup_in in E. destruct (parent v) as [j|] eqn:P; intro H.
    - exact (ViaParent k v j E P (IH j H)).
    - exact (AtRoot k v E P).
  Qed.
End Paths.

Definition owner_dec : forall x y : Owner, {x = y} + {x <> y}.
Proof. decide equality; auto using instance_id_eq_dec, function_id_eq_dec,
  package_id_eq_dec, N.eq_dec. Defined.

(* A row witness carries the property of the referenced declaration. *)
Definition HasRow {K V} (rows : FiniteTable K V) (k : K) (P : V -> Prop) :=
  exists v, In (k,v) rows /\ P v.
Definition rowb {K V} (dec : forall x y : K, {x = y} + {x <> y})
    (rows : FiniteTable K V) (k : K) (test : V -> bool) :=
  match table_lookup dec k rows with Some v => test v | None => false end.
Lemma rowb_sound {K V} dec (rows : FiniteTable K V) k test (P : V -> Prop) :
  (forall v, test v = true -> P v) -> rowb dec rows k test = true -> HasRow rows k P.
Proof.
  intros H. unfold rowb. destruct (table_lookup dec k rows) as [v|] eqn:E; [|discriminate].
  intro T. exists v. split; [now apply lookup_in in E|now apply H].
Qed.

(* Keep the decision transparent so closed designs reduce in the kernel. *)
Definition distinct_dec {K} (dec : forall x y : K, {x = y} + {x <> y})
    (xs : list K) : {NoDup xs} + {~ NoDup xs}.
Proof.
  induction xs as [|x xs IH]; [left; constructor|].
  destruct (in_dec dec x xs) as [M|M].
  - right; intro H; inversion H; contradiction.
  - destruct IH; [left; now constructor|right; intro H; inversion H; contradiction].
Defined.

Definition distinctb {K} (dec : forall x y : K, {x = y} + {x <> y}) (xs : list K) :=
  if distinct_dec dec xs then true else false.
Definition memberb {K} (dec : forall x y : K, {x = y} + {x <> y}) (k : K) xs :=
  if in_dec dec k xs then true else false.

Section Hierarchy.
Context (d : TypedDesign).

Definition OwnerExists (o : Owner) : Prop :=
  match o with
  | InstanceOwner i => Resolves (instance_table d) i
  | FunctionOwner i => Resolves (function_table d) i
  | PackageOwner i => Resolves (package_table d) i
  | UnitOwner _ => True
  end.
Definition ownerExistsb (o : Owner) : bool :=
  match o with
  | InstanceOwner i => resolvesb instance_id_eq_dec (instance_table d) i
  | FunctionOwner i => resolvesb function_id_eq_dec (function_table d) i
  | PackageOwner i => resolvesb package_id_eq_dec (package_table d) i
  | UnitOwner _ => true
  end.
Lemma ownerExistsb_sound o : ownerExistsb o = true -> OwnerExists o.
Proof. destruct o; simpl; try apply resolvesb_sound; auto. Qed.

(* Cyclith stores lexical parents within one owner. A function's environment
   and package imports are separate from these links (ownership.py). *)
Definition ScopeOK (k : ScopeId) (sc : Scope) :=
  OwnerExists (scope_owner sc) /\
  ReachesRoot (scope_table d) scope_parent k /\
  (match scope_parent sc with
   | None => True
   | Some p => HasRow (scope_table d) p (fun s => scope_owner s = scope_owner sc)
   end) /\ NoDup (scope_declarations sc) /\
  Forall (fun i => HasRow (symbol_table d) i (fun s =>
    symbol_scope s = k /\ symbol_owner s = scope_owner sc)) (scope_declarations sc).
Definition SymbolOK (i : SymbolId) (s : Symbol) :=
  HasRow (scope_table d) (symbol_scope s) (fun sc =>
    scope_owner sc = symbol_owner s /\ In i (scope_declarations sc)).
Definition InstanceOK (i : InstanceId) (e : InstanceEntry) :=
  ReachesRoot (instance_table d) instance_parent i /\
  (match instance_parent e with
   | None => In i (roots d)
   | Some p => HasRow (instance_table d) p (fun a => In i (selected_children a))
   end) /\ NoDup (selected_children e) /\
  Forall (fun j => HasRow (instance_table d) j (fun c => instance_parent c = Some i))
    (selected_children e) /\
  HasRow (scope_table d) (instance_scope e) (fun sc =>
    scope_owner sc = InstanceOwner i /\ scope_kind sc = ModuleScope /\
    scope_parent sc = None /\ scope_declarations sc = declarations e) /\
  Forall (fun k => HasRow (scope_table d) k (fun sc =>
    scope_owner sc = InstanceOwner i /\ scope_kind sc = GenerateScope)) (generated_scopes e).
Definition WFHierarchy :=
  NoDup (roots d) /\
  Forall (fun i => HasRow (instance_table d) i (fun e => instance_parent e = None)) (roots d) /\
  Forall (fun r => InstanceOK (fst r) (snd r)) (instance_table d) /\
  Forall (fun r => ScopeOK (fst r) (snd r)) (scope_table d) /\
  Forall (fun r => SymbolOK (fst r) (snd r)) (symbol_table d).

Definition scopeOKb k sc :=
  ownerExistsb (scope_owner sc) &&
  reachesb scope_id_eq_dec (scope_table d) scope_parent (List.length (scope_table d)) k &&
  (match scope_parent sc with
   | None => true
   | Some p => rowb scope_id_eq_dec (scope_table d) p (fun s =>
       if owner_dec (scope_owner s) (scope_owner sc) then true else false)
   end) && distinctb symbol_id_eq_dec (scope_declarations sc) &&
  forallb (fun i => rowb symbol_id_eq_dec (symbol_table d) i (fun s =>
    if scope_id_eq_dec (symbol_scope s) k then
      if owner_dec (symbol_owner s) (scope_owner sc) then true else false else false))
    (scope_declarations sc).
Definition symbolOKb i s :=
  rowb scope_id_eq_dec (scope_table d) (symbol_scope s) (fun sc =>
    if owner_dec (scope_owner sc) (symbol_owner s) then
      memberb symbol_id_eq_dec i (scope_declarations sc) else false).
Definition instanceOKb i e :=
  reachesb instance_id_eq_dec (instance_table d) instance_parent (List.length (instance_table d)) i &&
  (match instance_parent e with
   | None => memberb instance_id_eq_dec i (roots d)
   | Some p => rowb instance_id_eq_dec (instance_table d) p (fun a =>
       memberb instance_id_eq_dec i (selected_children a))
   end) && distinctb instance_id_eq_dec (selected_children e) &&
  forallb (fun j => rowb instance_id_eq_dec (instance_table d) j (fun c =>
    match instance_parent c with Some p => if instance_id_eq_dec p i then true else false
                               | None => false end)) (selected_children e) &&
  rowb scope_id_eq_dec (scope_table d) (instance_scope e) (fun sc =>
    if owner_dec (scope_owner sc) (InstanceOwner i) then
      match scope_kind sc, scope_parent sc with
      | ModuleScope, None => if list_eq_dec symbol_id_eq_dec (scope_declarations sc) (declarations e)
                             then true else false
      | _, _ => false end else false) &&
  forallb (fun k => rowb scope_id_eq_dec (scope_table d) k (fun sc =>
    if owner_dec (scope_owner sc) (InstanceOwner i) then
      match scope_kind sc with GenerateScope => true | _ => false end else false)) (generated_scopes e).
Definition checkHierarchy :=
  distinctb instance_id_eq_dec (roots d) &&
  forallb (fun i => rowb instance_id_eq_dec (instance_table d) i (fun e =>
    match instance_parent e with None => true | Some _ => false end)) (roots d) &&
  forallb (fun r => instanceOKb (fst r) (snd r)) (instance_table d) &&
  forallb (fun r => scopeOKb (fst r) (snd r)) (scope_table d) &&
  forallb (fun r => symbolOKb (fst r) (snd r)) (symbol_table d).

Local Ltac decisions H :=
  try unfold distinctb in H; try unfold memberb in H;
  repeat match type of H with
  | context [if ?q then _ else _] => destruct q; try discriminate
  | context [match ?q with _ => _ end] => destruct q; try discriminate
  end; auto; try congruence; repeat split; auto; congruence.
Local Ltac each H := apply Forall_forall; rewrite forallb_forall in H;
  intros x M; specialize (H x M).
Local Ltac witness H := eapply rowb_sound; [|exact H]; intros v T; cbn beta in T; decisions T.

Lemma scopeOKb_sound k sc : scopeOKb k sc = true -> ScopeOK k sc.
Proof.
  unfold scopeOKb, ScopeOK. rewrite !andb_true_iff. intros [[[[O R] P] U] D].
  split; [now apply ownerExistsb_sound|]. split; [now apply reachesb_sound in R|].
  split; [destruct (scope_parent sc); [witness P|exact I]|].
  split; [decisions U|]. each D. witness D.
Qed.
Lemma instanceOKb_sound i e : instanceOKb i e = true -> InstanceOK i e.
Proof.
  unfold instanceOKb, InstanceOK. rewrite !andb_true_iff. intros [[[[[R P] U] C] S] G].
  split; [now apply reachesb_sound in R|].
  split; [destruct (instance_parent e); [witness P|decisions P]|].
  split; [decisions U|]. split; [each C; witness C|].
  split; [witness S|]. each G. witness G.
Qed.
Theorem checkHierarchy_sound : checkHierarchy = true -> WFHierarchy.
Proof.
  unfold checkHierarchy, WFHierarchy. rewrite !andb_true_iff. intros [[[[U R] E] S] D].
  split; [decisions U|]. split; [each R; witness R|].
  split; [each E; now apply instanceOKb_sound|].
  split; [each S; now apply scopeOKb_sound|].
  each D. unfold symbolOKb in D. unfold SymbolOK. witness D.
Qed.
End Hierarchy.
