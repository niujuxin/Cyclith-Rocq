From Stdlib Require Import FMapPositive.
Require Import Cyclith.IR.IR.
Import ListNotations.

(* Cyclith keys identify elaborated objects, not source names. Even duplicate
   copies of an identical row would make enumeration count an object twice. *)
Definition UniqueKeys {I A} (rows : FiniteTable I A) := NoDup (map fst rows).
Definition Resolves {I A} (rows : FiniteTable I A) (k : I) :=
  exists v, In (k, v) rows.

Section Lookup.
  Context {I A : Type} (dec : forall x y : I, {x = y} + {x <> y}).

  Lemma lookup_in (rows : FiniteTable I A) k v :
    table_lookup dec k rows = Some v -> In (k, v) rows.
  Proof.
    induction rows as [|[i a] tail IH]; simpl; [discriminate|].
    destruct (dec k i) as [->|_].
    - intros H; inversion H; now left.
    - intros H; right; now apply IH.
  Qed.

  Theorem lookup_spec (rows : FiniteTable I A) k v :
    UniqueKeys rows -> (table_lookup dec k rows = Some v <-> In (k, v) rows).
  Proof.
    intro H; split; [apply lookup_in|].
    unfold UniqueKeys in H. induction rows as [|[i a] tail IH]; simpl; [tauto|].
    inversion H as [|? ? fresh unique]; subst.
    intros [E|member].
    - inversion E; subst. destruct (dec k k); congruence.
    - destruct (dec k i) as [->|_].
      + exfalso; apply fresh. exact (in_map fst tail (i,v) member).
      + now apply IH.
  Qed.

  Definition resolvesb (rows : FiniteTable I A) (k : I) : bool :=
    match table_lookup dec k rows with Some _ => true | None => false end.

  Lemma resolvesb_sound (rows : FiniteTable I A) k :
    resolvesb rows k = true -> Resolves rows k.
  Proof.
    unfold resolvesb. destruct (table_lookup dec k rows) as [v|] eqn:E; [|discriminate].
    intros _. exists v. now apply lookup_in.
  Qed.

  Fixpoint uniqueKeysb (rows : FiniteTable I A) : bool :=
    match rows with
    | [] => true
    | (k, _) :: tail => negb (resolvesb tail k) && uniqueKeysb tail
    end.

  Lemma uniqueKeysb_spec (rows : FiniteTable I A) :
    uniqueKeysb rows = true <-> UniqueKeys rows.
  Proof.
    unfold UniqueKeys. induction rows as [|[i a] tail IH]; simpl.
    - split; constructor.
    - rewrite andb_true_iff, negb_true_iff, IH, NoDup_cons_iff.
      unfold resolvesb. destruct (table_lookup dec i tail) as [v|] eqn:E.
      + assert (H : In i (map fst tail)).
        { apply (in_map fst tail (i,v)). now apply lookup_in. }
        split; intros [F _]; [discriminate|contradiction].
      + split; intros [_ U]; split; try assumption; try reflexivity.
        intros H. apply in_map_iff in H. destruct H as [[j v] [H M]].
        simpl in H; subst j. apply (lookup_spec tail i v U) in M. congruence.
  Qed.
  Definition keySet (rows : FiniteTable I A) (key : I -> positive) : PositiveMap.t unit :=
    fold_right (fun r m => PositiveMap.add (key (fst r)) tt m) (PositiveMap.empty unit) rows.

  Definition inKeySet (key : I -> positive) (s : PositiveMap.t unit) (k : I) : bool :=
    match PositiveMap.find (key k) s with Some _ => true | None => false end.

  Lemma inKeySet_resolves (key : I -> positive)
      (inj : forall x y, key x = key y -> x = y) (rows : FiniteTable I A) k :
    inKeySet key (keySet rows key) k = true -> Resolves rows k.
  Proof.
    unfold inKeySet, keySet.
    induction rows as [|[i a] tail IH]; simpl.
    - rewrite PositiveMap.gempty. discriminate.
    - destruct (Pos.eq_dec (key k) (key i)) as [E|D].
      + intros _. apply inj in E. subst i. exists a. now left.
      + rewrite PositiveMap.gso by congruence.
        intro H. destruct (IH H) as [v M]. exists v. now right.
  Qed.

  Lemma inKeySet_table_lookup (key : I -> positive)
      (inj : forall x y, key x = key y -> x = y) (rows : FiniteTable I A) k :
    inKeySet key (keySet rows key) k = resolvesb rows k.
  Proof.
    unfold inKeySet, keySet, resolvesb.
    induction rows as [|[i a] tail IH]; simpl.
    - rewrite PositiveMap.gempty. reflexivity.
    - destruct (dec k i) as [->|D].
      + now rewrite PositiveMap.gss.
      + rewrite PositiveMap.gso; [exact IH|].
        intro E. apply D. symmetry. now apply inj.
  Qed.

  Fixpoint uniqueKeysbFastAux (key : I -> positive) (seen : PositiveMap.t unit)
      (rows : FiniteTable I A) : bool :=
    match rows with
    | [] => true
    | (k, _) :: tail =>
      match PositiveMap.find (key k) seen with
      | Some _ => false
      | None => uniqueKeysbFastAux key (PositiveMap.add (key k) tt seen) tail
      end
    end.

  Definition uniqueKeysbFast (key : I -> positive) (rows : FiniteTable I A) : bool :=
    uniqueKeysbFastAux key (PositiveMap.empty unit) rows.

  Lemma uniqueKeysbFastAux_spec (key : I -> positive)
      (inj : forall x y, key x = key y -> x = y)
      (seen : PositiveMap.t unit) (rows : FiniteTable I A) :
    uniqueKeysbFastAux key seen rows = true <->
    UniqueKeys rows /\ forall k, In k (map fst rows) -> PositiveMap.find (key k) seen = None.
  Proof.
    revert seen. unfold UniqueKeys.
    induction rows as [|[i a] tail IH]; intros seen; simpl.
    - split; [intros _; split; [constructor|tauto]|reflexivity].
    - destruct (PositiveMap.find (key i) seen) as [[]|] eqn:F.
      + split; [discriminate|]. intros [_ H]. specialize (H i (or_introl eq_refl)). congruence.
      + rewrite IH, NoDup_cons_iff. split.
        * intros [U H]. split.
          -- split; [|exact U]. intro M.
             specialize (H i M). rewrite PositiveMap.gss in H. discriminate.
          -- intros k [<-|M]; [exact F|].
             specialize (H k M).
             destruct (Pos.eq_dec (key k) (key i)) as [E|D].
             ++ rewrite E, PositiveMap.gss in H. discriminate.
             ++ rewrite PositiveMap.gso in H by congruence. exact H.
        * intros [[Fresh U] H]. split; [exact U|].
          intros k M.
          destruct (Pos.eq_dec (key k) (key i)) as [E|D].
          -- apply inj in E. subst k. contradiction.
          -- rewrite PositiveMap.gso by congruence.
             exact (H k (or_intror M)).
  Qed.

  Lemma uniqueKeysbFast_spec (key : I -> positive)
      (inj : forall x y, key x = key y -> x = y) (rows : FiniteTable I A) :
    uniqueKeysbFast key rows = true <-> UniqueKeys rows.
  Proof.
    unfold uniqueKeysbFast. rewrite (uniqueKeysbFastAux_spec key inj).
    split; [tauto|]. intro U; split; [exact U|].
    intros k _. apply PositiveMap.gempty.
  Qed.

  Lemma uniqueKeysbFast_eq (key : I -> positive)
      (inj : forall x y, key x = key y -> x = y) (rows : FiniteTable I A) :
    uniqueKeysbFast key rows = uniqueKeysb rows.
  Proof.
    apply Bool.eq_true_iff_eq. rewrite (uniqueKeysbFast_spec key inj), uniqueKeysb_spec.
    reflexivity.
  Qed.
End Lookup.

Definition tblTypeKey (t : TypeId) := let 'TyId n := t in N.succ_pos n.
Definition tblFieldKey (t : FieldId) := let 'FldId n := t in N.succ_pos n.
Definition tblSymbolKey (t : SymbolId) := let 'SymId n := t in N.succ_pos n.
Definition tblScopeKey (t : ScopeId) := let 'ScId n := t in N.succ_pos n.
Definition tblDefKey (t : DefinitionId) := let 'DefId n := t in N.succ_pos n.
Definition tblFnKey (t : FunctionId) := let 'FnId n := t in N.succ_pos n.
Definition tblPkgKey (t : PackageId) := let 'PkgId n := t in N.succ_pos n.
Definition tblProcKey (t : ProcessId) := let 'ProcId n := t in N.succ_pos n.
Definition tblPortKey (t : PortId) := let 'PtId n := t in N.succ_pos n.
Definition tblInstKey (t : InstanceId) := let 'InstId n := t in N.succ_pos n.

Lemma succ_pos_inj a b : N.succ_pos a = N.succ_pos b -> a = b.
Proof.
  intro H. apply (f_equal (fun p => N.pred (N.pos p))) in H.
  rewrite !N.succ_pos_spec, !N.pred_succ in H. exact H.
Qed.

Lemma tblTypeKey_inj a b : tblTypeKey a = tblTypeKey b -> a = b.
Proof. destruct a, b; simpl; intro H; f_equal; exact (succ_pos_inj _ _ H). Qed.
Lemma tblFieldKey_inj a b : tblFieldKey a = tblFieldKey b -> a = b.
Proof. destruct a, b; simpl; intro H; f_equal; exact (succ_pos_inj _ _ H). Qed.
Lemma tblSymbolKey_inj a b : tblSymbolKey a = tblSymbolKey b -> a = b.
Proof. destruct a, b; simpl; intro H; f_equal; exact (succ_pos_inj _ _ H). Qed.
Lemma tblScopeKey_inj a b : tblScopeKey a = tblScopeKey b -> a = b.
Proof. destruct a, b; simpl; intro H; f_equal; exact (succ_pos_inj _ _ H). Qed.
Lemma tblDefKey_inj a b : tblDefKey a = tblDefKey b -> a = b.
Proof. destruct a, b; simpl; intro H; f_equal; exact (succ_pos_inj _ _ H). Qed.
Lemma tblFnKey_inj a b : tblFnKey a = tblFnKey b -> a = b.
Proof. destruct a, b; simpl; intro H; f_equal; exact (succ_pos_inj _ _ H). Qed.
Lemma tblPkgKey_inj a b : tblPkgKey a = tblPkgKey b -> a = b.
Proof. destruct a, b; simpl; intro H; f_equal; exact (succ_pos_inj _ _ H). Qed.
Lemma tblProcKey_inj a b : tblProcKey a = tblProcKey b -> a = b.
Proof. destruct a, b; simpl; intro H; f_equal; exact (succ_pos_inj _ _ H). Qed.
Lemma tblPortKey_inj a b : tblPortKey a = tblPortKey b -> a = b.
Proof. destruct a, b; simpl; intro H; f_equal; exact (succ_pos_inj _ _ H). Qed.
Lemma tblInstKey_inj a b : tblInstKey a = tblInstKey b -> a = b.
Proof. destruct a, b; simpl; intro H; f_equal; exact (succ_pos_inj _ _ H). Qed.

Definition keySetElems (m : PositiveMap.t unit) : list SymbolId :=
  map (fun kv => SymId (N.pred (N.pos (fst kv)))) (PositiveMap.elements m).

Lemma inKeySet_keySetElems_iff (m : PositiveMap.t unit) (x : SymbolId) :
  inKeySet tblSymbolKey m x = true <-> In x (keySetElems m).
Proof.
  unfold inKeySet, keySetElems. split.
  - destruct (PositiveMap.find (tblSymbolKey x) m) as [[]|] eqn:F; [|discriminate].
    intros _. apply in_map_iff. exists (tblSymbolKey x, tt). split.
    + destruct x as [n]. unfold tblSymbolKey, fst. f_equal.
      rewrite N.succ_pos_spec. apply N.pred_succ.
    + apply PositiveMap.find_2, PositiveMap.elements_1 in F.
      apply SetoidList.InA_alt in F as [[k v] [Ek Mk]].
      destruct Ek as [Ek1 Ek2]; simpl in Ek1, Ek2. rewrite Ek1, Ek2. exact Mk.
  - intros H. apply in_map_iff in H as [[k []] [Ex Mk]].
    cbn [fst] in Ex. subst x.
    assert (Hk : tblSymbolKey (SymId (N.pred (N.pos k))) = k).
    { unfold tblSymbolKey.
      assert (E : N.pos (N.succ_pos (N.pred (N.pos k))) = N.pos k)
        by (rewrite N.succ_pos_spec, N.succ_pred; [reflexivity|discriminate]).
      injection E. auto. }
    assert (F : PositiveMap.MapsTo k tt m).
    { apply PositiveMap.elements_2. apply SetoidList.InA_alt. exists (k, tt). repeat split; auto. }
    apply PositiveMap.find_1 in F. rewrite Hk, F. reflexivity.
Qed.

Definition roots (d : TypedDesign) := ne_head (design_roots d) :: ne_tail (design_roots d).

(* These references connect Slang ValueSymbol declarations to their type,
   lexical scope and definition. Visibility at a use site is a separate rule. *)
Definition SymbolRefs (d : TypedDesign) (s : Symbol) : Prop :=
  Resolves (type_table d) (symbol_type s) /\
  Resolves (scope_table d) (symbol_scope s) /\
  Resolves (definition_table d) (symbol_definition s).

Definition checkSymbolRefs (d : TypedDesign) (s : Symbol) : bool :=
  resolvesb type_id_eq_dec (type_table d) (symbol_type s) &&
  resolvesb scope_id_eq_dec (scope_table d) (symbol_scope s) &&
  resolvesb definition_id_eq_dec (definition_table d) (symbol_definition s).

Definition WFTables (d : TypedDesign) : Prop :=
  UniqueKeys (type_table d) /\
  UniqueKeys (field_table d) /\
  UniqueKeys (symbol_table d) /\
  UniqueKeys (scope_table d) /\
  UniqueKeys (definition_table d) /\
  UniqueKeys (function_table d) /\
  UniqueKeys (package_table d) /\
  UniqueKeys (process_table d) /\
  UniqueKeys (port_table d) /\
  UniqueKeys (instance_table d) /\
  Forall (Resolves (instance_table d)) (roots d) /\
  Forall (fun row => SymbolRefs d (snd row)) (symbol_table d).

Definition checkTables (d : TypedDesign) : bool :=
  uniqueKeysbFast tblTypeKey (type_table d) &&
  uniqueKeysbFast tblFieldKey (field_table d) &&
  uniqueKeysbFast tblSymbolKey (symbol_table d) &&
  uniqueKeysbFast tblScopeKey (scope_table d) &&
  uniqueKeysbFast tblDefKey (definition_table d) &&
  uniqueKeysbFast tblFnKey (function_table d) &&
  uniqueKeysbFast tblPkgKey (package_table d) &&
  uniqueKeysbFast tblProcKey (process_table d) &&
  uniqueKeysbFast tblPortKey (port_table d) &&
  uniqueKeysbFast tblInstKey (instance_table d) &&
  let instSet := keySet (instance_table d) tblInstKey in
  let typeSet := keySet (type_table d) tblTypeKey in
  let scopeSet := keySet (scope_table d) tblScopeKey in
  let defSet := keySet (definition_table d) tblDefKey in
  forallb (inKeySet tblInstKey instSet) (roots d) &&
  forallb (fun row => let s := snd row in
    inKeySet tblTypeKey typeSet (symbol_type s) &&
    inKeySet tblScopeKey scopeSet (symbol_scope s) &&
    inKeySet tblDefKey defSet (symbol_definition s)) (symbol_table d).

Theorem checkTables_sound d : checkTables d = true -> WFTables d.
Proof.
  unfold checkTables, WFTables.
  cbn zeta.
  rewrite !andb_true_iff,
    (uniqueKeysbFast_spec tblTypeKey tblTypeKey_inj),
    (uniqueKeysbFast_spec tblFieldKey tblFieldKey_inj),
    (uniqueKeysbFast_spec tblSymbolKey tblSymbolKey_inj),
    (uniqueKeysbFast_spec tblScopeKey tblScopeKey_inj),
    (uniqueKeysbFast_spec tblDefKey tblDefKey_inj),
    (uniqueKeysbFast_spec tblFnKey tblFnKey_inj),
    (uniqueKeysbFast_spec tblPkgKey tblPkgKey_inj),
    (uniqueKeysbFast_spec tblProcKey tblProcKey_inj),
    (uniqueKeysbFast_spec tblPortKey tblPortKey_inj),
    (uniqueKeysbFast_spec tblInstKey tblInstKey_inj),
    !forallb_forall.
  intros H. repeat match goal with H0 : _ /\ _ |- _ => destruct H0 end.
  repeat split; try assumption.
  - apply Forall_forall. intros k M.
    match goal with HR : forall x, In x (roots d) -> _ |- _ =>
      exact (inKeySet_resolves tblInstKey tblInstKey_inj _ _ (HR k M)) end.
  - apply Forall_forall. intros row M.
    match goal with HS : forall r, In r (symbol_table d) -> _ |- _ =>
      specialize (HS row M); rewrite !andb_true_iff in HS; destruct HS as [[T L] D] end.
    repeat split.
    + exact (inKeySet_resolves tblTypeKey tblTypeKey_inj _ _ T).
    + exact (inKeySet_resolves tblScopeKey tblScopeKey_inj _ _ L).
    + exact (inKeySet_resolves tblDefKey tblDefKey_inj _ _ D).
Qed.
