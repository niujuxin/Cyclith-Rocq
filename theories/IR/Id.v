From Stdlib Require Export NArith ZArith String List Bool.
Scheme All for list.
Scheme All for option.

(* Cyclith assigns keys to Slang types, symbols and elaborated instances. Two instances
   of one module can share source spans without sharing storage (IEEE 1800-2023 §23.3). *)
Inductive TypeId := TyId : N -> TypeId.
Inductive SymbolId := SymId : N -> SymbolId.
Inductive ScopeId := ScId : N -> ScopeId.
Inductive InstanceId := InstId : N -> InstanceId.
Inductive DefinitionId := DefId : N -> DefinitionId.
Inductive FunctionId := FnId : N -> FunctionId.
Inductive PackageId := PkgId : N -> PackageId.
Inductive ProcessId := ProcId : N -> ProcessId.
Inductive PortId := PtId : N -> PortId.
Inductive FieldId := FldId : N -> FieldId.
Inductive OccurrenceId := OccId : N -> OccurrenceId.
Inductive SourceOccurrenceId := SrcOccId : N -> SourceOccurrenceId.
Inductive FileId := FlId : N -> FileId.

Definition type_id_eq_dec : forall x y : TypeId, {x = y} + {x <> y}.
Proof. decide equality; apply N.eq_dec. Defined.
Definition symbol_id_eq_dec : forall x y : SymbolId, {x = y} + {x <> y}.
Proof. decide equality; apply N.eq_dec. Defined.
Definition scope_id_eq_dec : forall x y : ScopeId, {x = y} + {x <> y}.
Proof. decide equality; apply N.eq_dec. Defined.
Definition instance_id_eq_dec : forall x y : InstanceId, {x = y} + {x <> y}.
Proof. decide equality; apply N.eq_dec. Defined.
Definition definition_id_eq_dec : forall x y : DefinitionId, {x = y} + {x <> y}.
Proof. decide equality; apply N.eq_dec. Defined.
Definition function_id_eq_dec : forall x y : FunctionId, {x = y} + {x <> y}.
Proof. decide equality; apply N.eq_dec. Defined.
Definition package_id_eq_dec : forall x y : PackageId, {x = y} + {x <> y}.
Proof. decide equality; apply N.eq_dec. Defined.
Definition process_id_eq_dec : forall x y : ProcessId, {x = y} + {x <> y}.
Proof. decide equality; apply N.eq_dec. Defined.
Definition port_id_eq_dec : forall x y : PortId, {x = y} + {x <> y}.
Proof. decide equality; apply N.eq_dec. Defined.
Definition field_id_eq_dec : forall x y : FieldId, {x = y} + {x <> y}.
Proof. decide equality; apply N.eq_dec. Defined.
Definition occurrence_id_eq_dec : forall x y : OccurrenceId, {x = y} + {x <> y}.
Proof. decide equality; apply N.eq_dec. Defined.
Definition source_occurrence_id_eq_dec : forall x y : SourceOccurrenceId, {x = y} + {x <> y}.
Proof. decide equality; apply N.eq_dec. Defined.
Definition file_id_eq_dec : forall x y : FileId, {x = y} + {x <> y}.
Proof. decide equality; apply N.eq_dec. Defined.

Record NonEmpty (A : Type) := { ne_head : A; ne_tail : list A }.
Arguments ne_head {A} _.
Arguments ne_tail {A} _.
(* This carrier does not assert key uniqueness or successful reference resolution. *)
Definition FiniteTable (I A : Type) := list (I * A).
(* Stable first-key lookup. Duplicate keys remain malformed pending future WF. *)
Fixpoint table_lookup {I A : Type}
  (eq_dec : forall x y : I, {x = y} + {x <> y})
  (key : I) (entries : FiniteTable I A) : option A :=
  match entries with
  | nil => None
  | cons (k, value) rest => if eq_dec key k then Some value else table_lookup eq_dec key rest
  end.
(* Slang source ranges identify written syntax. Cyclith distinguishes its uses after
   elaboration: an implicit conversion need not have a separate source token. *)
Record SourceSpan := { source_file : FileId; begin_byte : N; end_byte : N }.
Record SourceAnchor := { source_occurrence : SourceOccurrenceId; anchor_span : SourceSpan }.
Inductive DerivedRole := ImplicitInserted | ContextPropagated | PortBindingOrigin
  | StaticMaterialization | ExpandedGenerateOrigin.
Inductive NoSourceKind := BuiltinTypeOrigin (name : string)
  | FrontendComputedTypeOrigin
  | RootEnvironmentOrigin.
Inductive Origin := WrittenOrigin (anchor : SourceAnchor) (instance : option InstanceId)
  | AnchoredDerivedOrigin (role : DerivedRole) (anchors : NonEmpty SourceAnchor) (instance : option InstanceId)
  | NoSourceOrigin (reason : NoSourceKind).
Record NodeAnn := { occurrence : OccurrenceId; node_origin : Origin }.
(* Slang Expression::type is the result at this node, including contextual
   sizing (§§11.6–11.8), not necessarily the declared type of the operand. *)
Record ExprAnn := { node_ann : NodeAnn; result_type : TypeId }.
