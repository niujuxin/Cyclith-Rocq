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
