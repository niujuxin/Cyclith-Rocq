Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Core.Tables Cyclith.Check.Core.Hierarchy Cyclith.Check.Core.Layout Cyclith.Check.Core.Expr Cyclith.Check.Core.Target Cyclith.Check.Core.Assignment Cyclith.Check.Core.Stmt.
Import ListNotations.

(* IEEE 1800-2023 §§12, 13, 23: use the lexical chain at each statement.
   A module item has no scope ID in Cyclith: only module/generate storage is
   visible there. A target view includes both storage and index reads. *)
Inductive Use := Ref : option ScopeId -> SymbolId -> Use
  | Enter : ScopeId -> ScopeId -> Use | Invoke : FunctionId -> Use.
Fixpoint refs (k : option ScopeId) (x : Expr) : list Use := match x with
  | ERead _ i => [Ref k i] | EConstant _ _ => []
  | EConvert _ _ y | EUnary _ _ y | EReplicate _ _ y | EMember _ y _
  | EBuiltinValue _ _ y => refs k y
  | EBinary _ _ y z => refs k y ++ refs k z
  | EConditional _ c y z => refs k c ++ refs k y ++ refs k z
  | ESelect _ y s => refs k y ++ indexRefs k s
  | ECall _ fn xs => Invoke fn :: argRefs k xs
  | EConcat _ xs | EAggregate _ _ _ xs => argRefs k xs end
with argRefs k (xs : ExprSeq) : list Use := match xs with
  | ENil => [] | ECons x rest => refs k x ++ argRefs k rest end
with indexRefs k (s : Selection) : list Use := match s with
  | FixedPart _ => []
  | ElementIndex x | IndexedPartUp x _ | IndexedPartDown x _ => refs k x end.
Definition optionalRefs k (v : option Expr) := match v with
  | None => [] | Some x => refs (Some k) x end.
Fixpoint stmtUses k (s : Stmt) : list Use := match s with
  | SNull _ => []
  | SBlock _ j _ xs => Enter k j :: seqUses j xs
  | SDeclare _ _ v | SReturn _ v => optionalRefs k v
  | SAssign a => refs (Some k) (targetView (assignment_target a)) ++ refs (Some k) (rhsView a)
  | SIncDec _ l _ _ _ => refs (Some k) (targetView l)
  | SIf _ _ x y z => refs (Some k) x ++ stmtUses k y ++
      match z with None => [] | Some b => stmtUses k b end
  | SCase _ _ _ x arms => refs (Some k) x ++ armUses k arms
  | SRepeat _ x body => refs (Some k) x ++ stmtUses k body
  | SFor _ j init stop steps body => Enter k j ::
      (seqUses j init ++ optionalRefs j stop ++ seqUses j steps ++ stmtUses j body)
  | SForeach _ j x _ body => Enter k j :: (refs (Some k) x ++ stmtUses j body) end
with seqUses k (xs : StmtSeq) : list Use := match xs with
  | SNil => [] | SCons s rest => stmtUses k s ++ seqUses k rest end
with armUses k (xs : CaseArmSeq) : list Use := match xs with
  | CANil => [] | CADefault _ s rest => stmtUses k s ++ armUses k rest
  | CACons _ ls s rest => flat_map (fun l => match l with
      | ValueLabel x => refs (Some k) x | MaskLabel _ => [] end) (items ls) ++
      stmtUses k s ++ armUses k rest end.

Lemma all_sound {A} (P : A -> Prop) (b : A -> bool) xs :
  (forall x, b x = true -> P x) -> forallb b xs = true -> Forall P xs.
Proof. intros F H. apply Forall_forall. rewrite forallb_forall in H. auto. Qed.
Lemma member_sound {A} dec (x : A) xs : memberb dec x xs = true -> In x xs.
Proof. unfold memberb. destruct (in_dec _ _ _); congruence. Qed.
Lemma distinct_sound {A} dec (xs : list A) : distinctb dec xs = true -> NoDup xs.
Proof. unfold distinctb. destruct (distinct_dec _ _); congruence. Qed.
Definition equalb {A} (dec : forall x y : A, {x=y}+{x<>y}) x y := if dec x y then true else false.
Lemma equal_sound {A} dec (x y : A) : equalb dec x y = true -> x = y.
Proof. unfold equalb. destruct (dec x y); congruence. Qed.

Section Visibility.
Context (d : TypedDesign).
Inductive Encloses (outer : ScopeId) : ScopeId -> Prop :=
| SameScope : Encloses outer outer
| ParentScope k sc j : In (k,sc) (scope_table d) -> scope_parent sc = Some j ->
    Encloses outer j -> Encloses outer k.
Fixpoint enclosesb n outer k := match n with
  | O => false | S m => if scope_id_eq_dec outer k then true else
    match table_lookup scope_id_eq_dec k (scope_table d) with
    | Some sc => match scope_parent sc with Some j => enclosesb m outer j | None => false end
    | None => false end end.
Lemma enclosesb_sound n outer k : enclosesb n outer k = true -> Encloses outer k.
Proof.
  revert k. induction n; intros k; [discriminate|]. cbn [enclosesb].
  destruct (scope_id_eq_dec outer k); [subst; intro; constructor|].
  destruct (table_lookup _ _ _) as [sc|] eqn:E; [|discriminate].
  destruct (scope_parent sc) as [j|] eqn:J; [|discriminate]. intro H.
  apply lookup_in in E. exact (ParentScope outer k sc j E J (IHn j H)).
Qed.
Definition AtSite (site : option ScopeId) k := match site with
  | Some j => Encloses k j
  | None => HasRow (scope_table d) k (fun sc => scope_kind sc = ModuleScope \/ scope_kind sc = GenerateScope) end.
Definition siteb (site : option ScopeId) k := match site with
  | Some j => enclosesb (List.length (scope_table d)) k j
  | None => rowb scope_id_eq_dec (scope_table d) k (fun sc => match scope_kind sc with
      | ModuleScope | GenerateScope => true | _ => false end) end.
Lemma siteb_sound site k : siteb site k = true -> AtSite site k.
Proof.
  destruct site; cbn [siteb AtSite]; [apply enclosesb_sound|].
  intro H. eapply rowb_sound; [|exact H]. intros sc M. cbn beta in M.
  destruct (scope_kind sc); try discriminate; auto.
Qed.
Definition Static s := exists c, static_value s = Some c.
Definition staticb s := match static_value s with Some _ => true | None => false end.
Lemma staticb_sound s : staticb s = true -> Static s.
Proof. unfold staticb, Static. destruct (static_value s); [eauto|discriminate]. Qed.
Definition External (o : Owner) i s : Prop := Static s /\ match o with
  | FunctionOwner f => HasRow (function_table d) f (fun fn => In i (resolved_static_environment fn))
  | _ => match symbol_owner s with PackageOwner _ | UnitOwner _ => True | _ => False end end.
Definition externalb (o : Owner) i s := staticb s && match o with
  | FunctionOwner f => rowb function_id_eq_dec (function_table d) f (fun fn =>
      memberb symbol_id_eq_dec i (resolved_static_environment fn))
  | _ => match symbol_owner s with PackageOwner _ | UnitOwner _ => true | _ => false end end.
Lemma externalb_sound o i s : externalb o i s = true -> External o i s.
Proof.
  unfold externalb, External. rewrite andb_true_iff. intros [S H]. split; [now apply staticb_sound|].
  destruct o; try solve [destruct (symbol_owner s); auto; discriminate].
  eapply rowb_sound; [|exact H]. intros fn M. now apply member_sound in M.
Qed.
Definition Visible o u : Prop := match u with
  | Ref k i => HasRow (symbol_table d) i (fun s =>
      (symbol_owner s = o /\ AtSite k (symbol_scope s)) \/ (symbol_owner s <> o /\ External o i s))
  | Enter k j => k = j \/ HasRow (scope_table d) j (fun sc => scope_parent sc = Some k)
  | Invoke f => Resolves (function_table d) f end.
Definition visibleb o u := match u with
  | Ref k i => rowb symbol_id_eq_dec (symbol_table d) i (fun s =>
      if owner_dec (symbol_owner s) o then siteb k (symbol_scope s) else externalb o i s)
  | Enter k j => if scope_id_eq_dec k j then true else rowb scope_id_eq_dec (scope_table d) j
      (fun sc => match scope_parent sc with Some p => equalb scope_id_eq_dec p k | _ => false end)
  | Invoke f => resolvesb function_id_eq_dec (function_table d) f end.
Lemma visibleb_sound o u : visibleb o u = true -> Visible o u.
Proof.
  destruct u as [k i|k j|f]; cbn [visibleb Visible].
  - intro H. eapply rowb_sound; [|exact H]. intros s M. cbn beta in M.
    destruct (owner_dec (symbol_owner s) o); [left; split; [assumption|now apply siteb_sound]|
      right; split; [assumption|now apply externalb_sound]].
  - destruct (scope_id_eq_dec k j); [auto|]. intro H. right. eapply rowb_sound; [|exact H].
    intros sc M. cbn beta in M. destruct (scope_parent sc); [f_equal; now apply equal_sound in M|discriminate].
  - apply resolvesb_sound.
Qed.
Definition UsesOK o := Forall (Visible o).
Definition usesb o := forallb (visibleb o).
Lemma usesb_sound o xs : usesb o xs = true -> UsesOK o xs.
Proof. apply all_sound, visibleb_sound. Qed.
End Visibility.
