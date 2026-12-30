From Stdlib Require Import FMapPositive.
Require Export Cyclith.Check.Core.CoreWF.
Import ListNotations.
Local Open Scope string_scope.

Inductive Entity :=
  | TyRow : TypeId -> Entity | FieldRow : FieldId -> Entity
  | SymRow : SymbolId -> Entity | ScopeRow : ScopeId -> Entity
  | DefRow : DefinitionId -> Entity | FnRow : FunctionId -> Entity
  | PkgRow : PackageId -> Entity | ProcRow : ProcessId -> Entity
  | PortRow : PortId -> Entity | InstRow : InstanceId -> Entity
  | ContinuousRow : InstanceId -> nat -> OccurrenceId -> Entity.

(* Half-open bit coordinates, with unpacked elements laid out consecutively
   in declaration order. Symbol keys are global across elaborated instances. *)
Record Span := BitsOf { storage : SymbolId; low : N; high : N }.
Inductive Diagnostic :=
  | WFError : string -> Entity -> Diagnostic
  | SyncBoundaryError : string -> Entity -> Diagnostic
  | ClockError : string -> Entity -> list SymbolId -> Diagnostic
  | DriverOverlapError : Entity -> Entity -> Span -> Span -> Diagnostic
  | CrossEdgeRaceError : ProcessId -> ProcessId -> Span -> Span -> Diagnostic
  | CallRecursionError : list FunctionId -> Diagnostic.
Inductive Verdict := Ok | Err : Diagnostic -> Verdict.

(* Lazy sequencing: a failure does not force later traversals in the VM. *)
Notation "x ';;' y" := (match x with Ok => y | Err problem => Err problem end)
  (at level 90, right associativity).
Fixpoint inspect {A} (f : A -> Verdict) xs := match xs with
  | [] => Ok | x :: rest => f x ;; inspect f rest end.
Lemma inspect_sound {A} (f : A -> Verdict) xs : inspect f xs = Ok ->
  forall x, In x xs -> f x = Ok.
Proof.
  induction xs as [|a xs IH]; cbn [inspect In]; [tauto|].
  destruct (f a) eqn:E; [|discriminate]. intros H x [<-|M]; auto.
Qed.

Definition failing {A} (b : A -> bool) (tag : A -> Entity) xs :=
  option_map tag (find (fun x => negb (b x)) xs).
Fixpoint duplicate {A B} dec (tag : A -> Entity) (xs : FiniteTable A B) :=
  match xs with [] => None | (k,_) :: rest =>
    if resolvesb dec rest k then Some (tag k) else duplicate dec tag rest end.
Definition firstEntity (fallback : Entity) xs :=
  fold_right (fun x y => match x with Some e => e | None => y end) fallback xs.
Definition badTable d := firstEntity (InstRow (ne_head (design_roots d))) [
  duplicate type_id_eq_dec TyRow (type_table d);
  duplicate field_id_eq_dec FieldRow (field_table d);
  duplicate symbol_id_eq_dec SymRow (symbol_table d);
  duplicate scope_id_eq_dec ScopeRow (scope_table d);
  duplicate definition_id_eq_dec DefRow (definition_table d);
  duplicate function_id_eq_dec FnRow (function_table d);
  duplicate package_id_eq_dec PkgRow (package_table d);
  duplicate process_id_eq_dec ProcRow (process_table d);
  duplicate port_id_eq_dec PortRow (port_table d);
  duplicate instance_id_eq_dec InstRow (instance_table d);
  failing (resolvesb instance_id_eq_dec (instance_table d)) InstRow (roots d);
  failing (fun r => checkSymbolRefs d (snd r)) (fun r => SymRow (fst r)) (symbol_table d)].
Definition badHierarchy d := firstEntity (InstRow (ne_head (design_roots d))) [
  duplicate instance_id_eq_dec InstRow (map (fun i => (i,tt)) (roots d));
  failing (fun i => rowb instance_id_eq_dec (instance_table d) i (fun e =>
    match instance_parent e with None => true | _ => false end)) InstRow (roots d);
  failing (fun r => instanceOKb d (fst r) (snd r)) (fun r => InstRow (fst r)) (instance_table d);
  failing (fun r => scopeOKb d (fst r) (snd r)) (fun r => ScopeRow (fst r)) (scope_table d);
  failing (fun r => symbolOKb d (fst r) (snd r)) (fun r => SymRow (fst r)) (symbol_table d)].
Definition rowCheck {A B} name (tag : A -> Entity) (b : A -> B -> bool) rows :=
  inspect (fun r => if b (fst r) (snd r) then Ok else Err (WFError name (tag (fst r)))) rows.
Lemma rowCheck_sound {A B} name tag (b : A -> B -> bool) rows :
  rowCheck name tag b rows = Ok -> forallb (fun r => b (fst r) (snd r)) rows = true.
Proof.
  unfold rowCheck. intros H. apply forallb_forall. intros r M.
  pose proof (inspect_sound _ _ H r M) as E. cbn beta in E.
  destruct (b (fst r) (snd r)); congruence.
Qed.
(* Cached layout checker: indexes type/field/definition/symbol tables once
   and memoizes solved TypeId layouts in a PositiveMap. *)
Definition diagIndexRows {I A} (key : I -> positive) (rows : FiniteTable I A) : PositiveMap.t A :=
  fold_right (fun r m => PositiveMap.add (key (fst r)) (snd r) m) (PositiveMap.empty A) rows.

Lemma diagIndexRows_lookup {I A} (key : I -> positive)
    (inj : forall x y, key x = key y -> x = y)
    (dec : forall x y : I, {x = y} + {x <> y}) (rows : FiniteTable I A) k :
  PositiveMap.find (key k) (diagIndexRows key rows) = table_lookup dec k rows.
Proof.
  unfold diagIndexRows.
  induction rows as [|[i a] tail IH]; simpl.
  - apply PositiveMap.gempty.
  - destruct (dec k i) as [->|D].
    + apply PositiveMap.gss.
    + rewrite PositiveMap.gso; [exact IH|].
      intro E. apply D. symmetry. now apply inj.
Qed.

Lemma HasLayout_mono d h1 h2 i l :
  (h1 <= h2)%nat -> HasLayout d h1 i l -> HasLayout d h2 i l.
Proof.
  revert h2 i l. induction h1 as [|h1 IH]; intros h2 i l Le H; [contradiction|].
  destruct h2 as [|h2]; [inversion Le|].
  assert (Le' : (h1 <= h2)%nat) by (apply le_S_n; exact Le).
  cbn [HasLayout] in H |- *. destruct H as [e [InE Body]].
  exists e. split; [exact InE|].
  destruct (type_desc e) as [a|r j p|r j|def fs p|def j p ms|def j].
  - exact Body.
  - destruct Body as [q [HL S]]. exists q. split; [exact (IH _ _ _ Le' HL)|exact S].
  - destruct Body as [el [HL E]]. exists el. split; [exact (IH _ _ _ Le' HL)|exact E].
  - destruct Body as [Def [Fs E]]. split; [exact Def|]. split; [|exact E].
    clear -IH Le' Fs. revert Fs. generalize (0%N) (shape p) (items fs).
    intros idx tot ids. revert idx tot.
    induction ids as [|fid rest IHr]; intros idx tot Fs; cbn [Fields] in Fs |- *; [exact Fs|].
    destruct Fs as [f [q [w [st [InF [Own [Di [Off [HL [Rest Tot]]]]]]]]]].
    exists f, q, w, st. repeat split; try assumption.
    + exact (IH _ _ _ Le' HL).
    + exact (IHr _ _ Rest).
  - destruct Body as [Def [HL [Ms E]]]. split; [exact Def|].
    split; [exact (IH _ _ _ Le' HL)|split; assumption].
  - destruct Body as [Def HL]. split; [exact Def|exact (IH _ _ _ Le' HL)].
Qed.

Definition FieldsAny d (owner : TypeId) (index : N) (ids : list FieldId)
    (total : N * StateDomain) : Prop :=
  Fields d (fun i l => exists h, HasLayout d h i l) owner index ids total.

Lemma fieldsAny_to_height d owner ids index total :
  FieldsAny d owner index ids total ->
  exists h, Fields d (HasLayout d h) owner index ids total.
Proof.
  revert index total. induction ids as [|fid rest IH]; intros index total H.
  - exists 0%nat. exact H.
  - cbn [FieldsAny Fields] in H.
    destruct H as [f [p [w [st [InF [Own [Di [Off [[h1 HL1] [Rest Tot]]]]]]]]]].
    destruct (IH _ _ Rest) as [h2 Rest2].
    exists (Nat.max h1 h2). cbn [Fields].
    exists f, p, w, st. repeat split; try assumption.
    + eapply HasLayout_mono; [apply Nat.le_max_l|exact HL1].
    + clear -Rest2. revert Rest2. generalize (N.succ index) (w, st).
      induction rest as [|g gs IHg]; intros idx tot R; cbn [Fields] in R |- *; [exact R|].
      destruct R as [f' [p' [w' [st' [A [B [C [D [HL [Rs Tt]]]]]]]]]].
      exists f', p', w', st'. repeat split; try assumption.
      * eapply HasLayout_mono; [apply Nat.le_max_r|exact HL].
      * exact (IHg _ _ Rs).
Qed.

Definition LayoutCacheOk d (cache : PositiveMap.t Layout) : Prop :=
  forall i l, PositiveMap.find (tblTypeKey i) cache = Some l -> exists h, HasLayout d h i l.

Fixpoint fieldsOfMemo (fieldMap : PositiveMap.t FieldDecl)
    (child : TypeId -> PositiveMap.t Layout -> option Layout * PositiveMap.t Layout)
    (owner : TypeId) (index : N) (ids : list FieldId) (cache : PositiveMap.t Layout)
    : option (N * StateDomain) * PositiveMap.t Layout :=
  match ids with
  | [] => (Some (0%N, DeclaredTwoState), cache)
  | i :: rest =>
    match PositiveMap.find (tblFieldKey i) fieldMap with
    | Some f =>
      if type_id_eq_dec (field_owner f) owner then
      if N.eq_dec (declaration_index f) index then
      let '(ol, c1) := child (field_type f) cache in
      match ol with
      | Some (Packed p) =>
        let '(os, c2) := fieldsOfMemo fieldMap child owner (N.succ index) rest c1 in
        match os with
        | Some (w, state) =>
          if N.eq_dec (packed_lsb_offset f) w then
            (Some ((width p + w)%N, joinState (declared_state p) state), c2)
          else (None, c2)
        | None => (None, c2) end
      | _ => (None, c1) end else (None, cache) else (None, cache)
    | None => (None, cache) end
  end.

Lemma fieldsOfMemo_sound d fieldMap child owner ids index total cache cache' :
  fieldMap = diagIndexRows tblFieldKey (field_table d) ->
  (forall i c l c', LayoutCacheOk d c -> child i c = (Some l, c') ->
    (exists h, HasLayout d h i l) /\ LayoutCacheOk d c') ->
  LayoutCacheOk d cache ->
  fieldsOfMemo fieldMap child owner index ids cache = (Some total, cache') ->
  FieldsAny d owner index ids total /\ LayoutCacheOk d cache'.
Proof.
  intros FM IH. revert index total cache cache'.
  induction ids as [|i rest IHr]; intros index total cache cache' Ok H.
  - cbn [fieldsOfMemo] in H. inversion H; subst. split; [reflexivity|exact Ok].
  - cbn [fieldsOfMemo] in H. subst fieldMap.
    rewrite (diagIndexRows_lookup tblFieldKey tblFieldKey_inj field_id_eq_dec) in H.
    destruct (table_lookup field_id_eq_dec i (field_table d)) as [f|] eqn:F; [|discriminate].
    destruct (type_id_eq_dec (field_owner f) owner); [|discriminate].
    destruct (N.eq_dec (declaration_index f) index); [|discriminate].
    destruct (child (field_type f) cache) as [[[p|r el]|] c1] eqn:C; try discriminate.
    destruct (IH _ _ _ _ Ok C) as [HL1 Ok1].
    destruct (fieldsOfMemo _ _ _ _ rest c1) as [[[w st]|] c2] eqn:R; [|discriminate].
    destruct (N.eq_dec (packed_lsb_offset f) w); [|discriminate].
    inversion H; subst total c2.
    destruct (IHr _ _ _ _ Ok1 R) as [Fs Ok2].
    split; [|exact Ok2]. cbn [FieldsAny Fields].
    exists f, p, w, st. apply lookup_in in F. repeat split; auto.
Qed.

Fixpoint layoutOfMemo (typeMap : PositiveMap.t TypeEntry) (fieldMap : PositiveMap.t FieldDecl)
    (defSet symSet : PositiveMap.t unit) (height : nat) (i : TypeId)
    (cache : PositiveMap.t Layout) : option Layout * PositiveMap.t Layout :=
  match PositiveMap.find (tblTypeKey i) cache with
  | Some l => (Some l, cache)
  | None =>
    match height with
    | O => (None, cache)
    | S h =>
      match PositiveMap.find (tblTypeKey i) typeMap with
      | None => (None, cache)
      | Some e =>
        let res :=
          match type_desc e with
          | TyIntegral a =>
            if shape_dec (shape (atomic_packed a)) (atomShape (atom a))
            then (Some (Packed (atomic_packed a)), cache) else (None, cache)
          | TyAlias def j =>
            if inKeySet tblDefKey defSet def then
              layoutOfMemo typeMap fieldMap defSet symSet h j cache
            else (None, cache)
          | TyUnpackedArray r j =>
            let '(ol, c1) := layoutOfMemo typeMap fieldMap defSet symSet h j cache in
            (option_map (Unpacked r) ol, c1)
          | TyPackedArray r j p =>
            let '(ol, c1) := layoutOfMemo typeMap fieldMap defSet symSet h j cache in
            match ol with
            | Some (Packed q) =>
              if shape_dec (shape p) ((extent r * width q)%N, declared_state q)
              then (Some (Packed p), c1) else (None, c1)
            | _ => (None, c1) end
          | TyPackedStruct def fs p =>
            if inKeySet tblDefKey defSet def then
              let '(os, c1) := fieldsOfMemo fieldMap (layoutOfMemo typeMap fieldMap defSet symSet h)
                i 0%N (items fs) cache in
              match os with
              | Some s => if shape_dec (shape p) s then (Some (Packed p), c1) else (None, c1)
              | None => (None, c1) end
            else (None, cache)
          | TyEnum def j p ms =>
            if inKeySet tblDefKey defSet def then
              let '(ol, c1) := layoutOfMemo typeMap fieldMap defSet symSet h j cache in
              match ol with
              | Some (Packed q) =>
                if packed_dec p q then
                  if forallb (fun m => (N.of_nat (List.length (enum_bits m)) =? width p)%N &&
                    inKeySet tblSymbolKey symSet (enum_symbol m)) (items ms)
                  then (Some (Packed p), c1) else (None, c1)
                else (None, c1)
              | _ => (None, c1) end
            else (None, cache)
          end in
        match res with
        | (Some l, c1) => (Some l, PositiveMap.add (tblTypeKey i) l c1)
        | (None, c1) => (None, c1)
        end
      end
    end
  end.

Lemma layoutOfMemo_sound d height :
  forall i cache l cache',
  LayoutCacheOk d cache ->
  layoutOfMemo (diagIndexRows tblTypeKey (type_table d))
    (diagIndexRows tblFieldKey (field_table d))
    (keySet (definition_table d) tblDefKey)
    (keySet (symbol_table d) tblSymbolKey)
    height i cache = (Some l, cache') ->
  (exists h, HasLayout d h i l) /\ LayoutCacheOk d cache'.
Proof.
  induction height as [|h IH]; intros i cache l cache' Ok H.
  - cbn [layoutOfMemo] in H.
    destruct (PositiveMap.find (tblTypeKey i) cache) as [l0|] eqn:F; [|discriminate].
    inversion H; subst. split; [exact (Ok i l F)|exact Ok].
  - cbn [layoutOfMemo] in H.
    destruct (PositiveMap.find (tblTypeKey i) cache) as [l0|] eqn:F.
    { inversion H; subst. split; [exact (Ok i l F)|exact Ok]. }
    rewrite (diagIndexRows_lookup tblTypeKey tblTypeKey_inj type_id_eq_dec) in H.
    destruct (table_lookup type_id_eq_dec i (type_table d)) as [e|] eqn:T; [|discriminate].
    assert (Commit : forall c1,
      (exists ht, HasLayout d ht i l) -> LayoutCacheOk d c1 ->
      (exists ht, HasLayout d ht i l) /\ LayoutCacheOk d (PositiveMap.add (tblTypeKey i) l c1)).
    { intros c1 HL Ok1. split; [exact HL|].
      intros k lk Fk. destruct (Pos.eq_dec (tblTypeKey k) (tblTypeKey i)) as [E|D].
      - apply tblTypeKey_inj in E. subst k. rewrite PositiveMap.gss in Fk.
        inversion Fk; subst. exact HL.
      - rewrite PositiveMap.gso in Fk by congruence. exact (Ok1 k lk Fk). }
    apply lookup_in in T.
    destruct (type_desc e) as [a|r j p|r j|def fs p|def j p ms|def j] eqn:Td.
    + destruct (shape_dec _ _) as [EqS|]; [|discriminate].
      inversion H; subst. apply Commit; [|exact Ok].
      exists 1%nat. cbn [HasLayout]. exists e. rewrite Td. split; [exact T|split; auto].
    + destruct (layoutOfMemo _ _ _ _ h j cache) as [[[q|? ?]|] c1] eqn:R; try discriminate.
      destruct (shape_dec _ _) as [EqS|]; [|discriminate].
      inversion H; subst.
      destruct (IH _ _ _ _ Ok R) as [[hj HLj] Ok1].
      apply Commit; [|exact Ok1].
      exists (S hj). cbn [HasLayout]. exists e. rewrite Td. split; [exact T|].
      exists q. split; [exact HLj|split; auto].
    + destruct (layoutOfMemo _ _ _ _ h j cache) as [[el|] c1] eqn:R; try discriminate.
      cbn [option_map] in H. inversion H; subst.
      destruct (IH _ _ _ _ Ok R) as [[hj HLj] Ok1].
      apply Commit; [|exact Ok1].
      exists (S hj). cbn [HasLayout]. exists e. rewrite Td. split; [exact T|].
      exists el. split; [exact HLj|reflexivity].
    + destruct (inKeySet tblDefKey _ def) eqn:D; [|discriminate].
      apply inKeySet_resolves in D; [|exact tblDefKey_inj].
      destruct (fieldsOfMemo _ _ i 0%N (items fs) cache) as [[s|] c1] eqn:Fs; [|discriminate].
      destruct (shape_dec (shape p) s) as [EqS|]; [|discriminate].
      inversion H; subst.
      destruct (fieldsOfMemo_sound d _ _ i (items fs) 0%N (shape p) cache c1 eq_refl IH Ok Fs) as [FA Ok1].
      apply fieldsAny_to_height in FA as [hf HF].
      apply Commit; [|exact Ok1].
      exists (S hf). cbn [HasLayout]. exists e. rewrite Td. split; [exact T|].
      repeat split; assumption.
    + destruct (inKeySet tblDefKey _ def) eqn:D; [|discriminate].
      apply inKeySet_resolves in D; [|exact tblDefKey_inj].
      destruct (layoutOfMemo _ _ _ _ h j cache) as [[[q|? ?]|] c1] eqn:R; try discriminate.
      destruct (packed_dec p q) as [Ep|]; [|discriminate]. subst q.
      destruct (forallb _ (items ms)) eqn:A; [|discriminate].
      inversion H; subst.
      destruct (IH _ _ _ _ Ok R) as [[hj HLj] Ok1].
      apply Commit; [|exact Ok1].
      exists (S hj). cbn [HasLayout]. exists e. rewrite Td. split; [exact T|].
      repeat split; try assumption.
      apply Forall_forall. rewrite forallb_forall in A. intros m Mm.
      specialize (A m Mm). rewrite andb_true_iff, N.eqb_eq in A.
      destruct A as [W Sym]. split; [exact W|].
      exact (inKeySet_resolves tblSymbolKey tblSymbolKey_inj _ _ Sym).
    + destruct (inKeySet tblDefKey _ def) eqn:D; [|discriminate].
      apply inKeySet_resolves in D; [|exact tblDefKey_inj].
      destruct (layoutOfMemo _ _ _ _ h j cache) as [[lj|] c1] eqn:R; [|discriminate].
      inversion H; subst.
      destruct (IH _ _ _ _ Ok R) as [[hj HLj] Ok1].
      apply Commit; [|exact Ok1].
      exists (S hj). cbn [HasLayout]. exists e. rewrite Td. split; [exact T|split; auto].
Qed.

Fixpoint checkLayoutsLoop (typeMap : PositiveMap.t TypeEntry) (fieldMap : PositiveMap.t FieldDecl)
    (defSet symSet : PositiveMap.t unit) (height : nat)
    (rows : FiniteTable TypeId TypeEntry) (cache : PositiveMap.t Layout) : Verdict :=
  match rows with
  | [] => Ok
  | (i, _) :: rest =>
    match layoutOfMemo typeMap fieldMap defSet symSet height i cache with
    | (Some _, cache') => checkLayoutsLoop typeMap fieldMap defSet symSet height rest cache'
    | (None, _) => Err (WFError "WFLayouts" (TyRow i))
    end
  end.

Definition checkLayoutsFast d : Verdict :=
  let typeMap := diagIndexRows tblTypeKey (type_table d) in
  let fieldMap := diagIndexRows tblFieldKey (field_table d) in
  let defSet := keySet (definition_table d) tblDefKey in
  let symSet := keySet (symbol_table d) tblSymbolKey in
  checkLayoutsLoop typeMap fieldMap defSet symSet (List.length (type_table d))
    (type_table d) (PositiveMap.empty Layout).

Lemma checkLayoutsLoop_sound d height rows cache :
  LayoutCacheOk d cache ->
  checkLayoutsLoop (diagIndexRows tblTypeKey (type_table d))
    (diagIndexRows tblFieldKey (field_table d))
    (keySet (definition_table d) tblDefKey)
    (keySet (symbol_table d) tblSymbolKey)
    height rows cache = Ok ->
  forall i e, In (i, e) rows -> exists h l, HasLayout d h i l.
Proof.
  revert cache. induction rows as [|[j a] rest IH]; intros cache Ok H i e M; [contradiction|].
  cbn [checkLayoutsLoop] in H.
  destruct (layoutOfMemo _ _ _ _ height j cache) as [[l|] cache'] eqn:R; [|discriminate].
  destruct (layoutOfMemo_sound d height j cache l cache' Ok R) as [[hj HLj] Ok'].
  destruct M as [E|M].
  - inversion E; subst. exists hj, l. exact HLj.
  - exact (IH cache' Ok' H i e M).
Qed.

Theorem checkLayoutsFast_sound d : checkLayoutsFast d = Ok -> WFLayouts d.
Proof.
  unfold checkLayoutsFast, WFLayouts.
  apply checkLayoutsLoop_sound.
  intros i l F. rewrite PositiveMap.gempty in F. discriminate.
Qed.

Definition foundationFast d :=
  if checkTables d then
    checkLayoutsFast d ;;
    (if checkHierarchy d then Ok else Err (WFError "WFHierarchy" (badHierarchy d)))
  else Err (WFError "WFTables" (badTable d)).

Definition checkCoreFast d := foundationFast d ;;
  rowCheck "TypeRefs" TyRow (typeRefsb d) (type_table d) ;;
  rowCheck "FieldRefs" FieldRow (fieldRefsb d) (field_table d) ;;
  rowCheck "GenerateLink" ScopeRow (generateLinkb d) (scope_table d) ;;
  rowCheck "Declared" SymRow (declaredb d) (symbol_table d) ;;
  rowCheck "WFFunction" FnRow (checkFunction d) (function_table d) ;;
  rowCheck "WFPackage" PkgRow (checkPackage d) (package_table d) ;;
  rowCheck "WFProcess" ProcRow (checkProcess d) (process_table d) ;;
  rowCheck "WFPort" PortRow (checkPort d) (port_table d) ;;
  rowCheck "ConfigOK" InstRow (configb d) (instance_table d) ;;
  rowCheck "WFInstance" InstRow (checkInstance d) (instance_table d).

Theorem checkCoreFast_sound d : checkCoreFast d = Ok -> WF d.
Proof.
  unfold checkCoreFast, foundationFast. destruct (checkTables d) eqn:T; [|discriminate].
  destruct (checkLayoutsFast d) eqn:L; [|discriminate].
  repeat match goal with
  | |- context [match rowCheck ?n ?t ?b ?rs with _ => _ end] =>
      let H := fresh in destruct (rowCheck n t b rs) eqn:H; [apply rowCheck_sound in H|discriminate]
  | |- context [if checkHierarchy d then _ else _] => destruct (checkHierarchy d) eqn:R; [|discriminate]
  end.
  intro Last. apply rowCheck_sound in Last.
  unfold WF.
  refine (conj (checkTables_sound d T) (conj (checkLayoutsFast_sound d L) (conj (checkHierarchy_sound d R) _))).
  repeat split.
  - apply Forall_forall. rewrite forallb_forall in H. intros r M; exact (typeRefsb_sound d _ _ (H r M)).
  - apply Forall_forall. rewrite forallb_forall in H0. intros r M; exact (fieldRefsb_sound d _ _ (H0 r M)).
  - apply Forall_forall. rewrite forallb_forall in H1. intros r M; exact (generateLinkb_sound d _ _ (H1 r M)).
  - apply Forall_forall. rewrite forallb_forall in H2. intros r M; exact (declaredb_sound d _ _ (H2 r M)).
  - apply Forall_forall. rewrite forallb_forall in H3. intros r M; exact (checkFunction_sound d _ _ (H3 r M)).
  - apply Forall_forall. rewrite forallb_forall in H4. intros r M; exact (checkPackage_sound d _ _ (H4 r M)).
  - apply Forall_forall. rewrite forallb_forall in H5. intros r M; exact (checkProcess_sound d _ _ (H5 r M)).
  - apply Forall_forall. rewrite forallb_forall in H6. intros r M; exact (checkPort_sound d _ _ (H6 r M)).
  - apply Forall_forall. rewrite forallb_forall in H7. intros r M; exact (configb_sound d _ _ (H7 r M)).
  - apply Forall_forall. rewrite forallb_forall in Last. intros r M; exact (checkInstance_sound d _ _ (Last r M)).
Qed.

Definition foundation d :=
  if checkTables d then
    rowCheck "WFLayouts" TyRow (fun i _ => match layoutOf d (List.length (type_table d)) i with
      | Some _ => true | _ => false end) (type_table d) ;;
    (if checkHierarchy d then Ok else Err (WFError "WFHierarchy" (badHierarchy d)))
  else Err (WFError "WFTables" (badTable d)).
Definition checkCore d := foundation d ;;
  rowCheck "TypeRefs" TyRow (typeRefsb d) (type_table d) ;;
  rowCheck "FieldRefs" FieldRow (fieldRefsb d) (field_table d) ;;
  rowCheck "GenerateLink" ScopeRow (generateLinkb d) (scope_table d) ;;
  rowCheck "Declared" SymRow (declaredb d) (symbol_table d) ;;
  rowCheck "WFFunction" FnRow (checkFunction d) (function_table d) ;;
  rowCheck "WFPackage" PkgRow (checkPackage d) (package_table d) ;;
  rowCheck "WFProcess" ProcRow (checkProcess d) (process_table d) ;;
  rowCheck "WFPort" PortRow (checkPort d) (port_table d) ;;
  rowCheck "ConfigOK" InstRow (configb d) (instance_table d) ;;
  rowCheck "WFInstance" InstRow (checkInstance d) (instance_table d).
Theorem checkCore_sound d : checkCore d = Ok -> WF d.
Proof.
  unfold checkCore, foundation. destruct (checkTables d) eqn:T; [|discriminate].
  repeat match goal with
  | |- context [match rowCheck ?n ?t ?b ?rs with _ => _ end] =>
      let H := fresh in destruct (rowCheck n t b rs) eqn:H; [apply rowCheck_sound in H|discriminate]
  | |- context [if checkHierarchy d then _ else _] => destruct (checkHierarchy d) eqn:R; [|discriminate]
  end.
  intro Last. apply rowCheck_sound in Last. apply checkWF_sound. unfold checkWF, checkLayouts.
  rewrite !andb_true_iff. repeat split; assumption.
Qed.
