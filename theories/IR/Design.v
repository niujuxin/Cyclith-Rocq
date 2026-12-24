Require Export Cyclith.IR.Stmt.

(* IEEE 1800-2023 §6; declarations.cpp classifies Slang ValueSymbol instances
   by use. For example, an output port and the variable it exposes have
   separate identities in the connection and storage tables. *)
Inductive ValueRole := InputStorage | OutputStorage | InternalNet | MutableVariable
  | LocalAutomatic | FormalInput | FunctionResult | ConstantSymbol | IteratorLocal
  | ParameterSymbol | GenvarConstant.
Inductive Owner := InstanceOwner (instance : InstanceId) | FunctionOwner (function_id : FunctionId)
  | PackageOwner (package_id : PackageId) | UnitOwner (index : N).
Inductive NetKind := WireNet | NoNet.
Inductive Lifetime := StaticLifetime | AutomaticLifetime.
Record Symbol := {
  symbol_name : string; symbol_type : TypeId; symbol_scope : ScopeId;
  symbol_owner : Owner; symbol_definition : DefinitionId; value_role : ValueRole;
  net_kind : NetKind; symbol_lifetime : Lifetime; static_value : option TypedConstant; symbol_origin : Origin
}.
Inductive ScopeKind := UnitScope | PackageScope | ModuleScope | GenerateScope | BlockScope | FunctionScope | LoopScope.
(* GenerateBlockArraySymbol and GenerateBlockSymbol (§§27.4–27.5) identify
   elaborated iterations and selected branches, not runtime loops or tests. *)
Record GenerateOccurrence := {
  construct_ordinal : N; declared_index : option Z; external_name : string
}.
Record Scope := {
  scope_kind : ScopeKind; scope_owner : Owner; scope_parent : option ScopeId;
  scope_name : option string; scope_declarations : list SymbolId;
  generate_occurrence : option GenerateOccurrence; scope_origin : Origin
}.
(* functions.cpp maps SubroutineSymbol (§13.4) to a body and ordered formals;
   references in the body use symbol IDs, not textual argument names. *)
Record Formal := { formal_symbol : SymbolId }.
Record Function := {
  function_definition : DefinitionId; lexical_scope : ScopeId;
  resolved_static_environment : list SymbolId; formals : list Formal;
  return_type : TypeId; result_symbol : SymbolId; local_symbols : list SymbolId;
  function_body : Stmt; function_lifetime : Lifetime; function_origin : Origin
}.
(* PackageSymbol, ExplicitImportSymbol and WildcardImportSymbol (§§26.2–26.3):
   globals.cpp retains provenance after Slang has resolved each use. *)
Record PackageImport := {
  imported_package : PackageId; wildcard_import : bool; imported_names : list DefinitionId; import_origin : Origin
}.
Record Package := {
  package_definition : DefinitionId; package_scope : ScopeId; package_constants : list SymbolId;
  package_types : list TypeId; package_functions : list FunctionId; package_imports : list PackageImport
}.
Inductive DefinitionKind := ModuleDefinition | PackageDefinition | FunctionDefinition
  | TypeDefinition | ValueDeclarationDefinition | FieldDefinition.
Record DefinitionEntry := {
  definition_kind : DefinitionKind; definition_name : string;
  definition_source : option SourceOccurrenceId; definition_origin : Origin
}.

(* For an output connection (§23.3), hierarchy.cpp finds Slang EmptyArgument
   under any ConversionExpression in the connection assignment. This hole
   receives the child value; it does not mean the port was left open. *)
Inductive OutputContext := ChildResult (ty : TypeId)
  | OutputConvert (conversion : Conversion) (operand : OutputContext).
Inductive PortDirection := PortInput | PortOutput.
Inductive AssociationForm := Positional | Named | NamedShorthand | Wildcard.
Inductive OpenReason := ExplicitOpen | OmittedAssociation.
(* Slang PortSymbol identifies the formal. A parent supplies an expression
   for an input but a write target for an output, independently of named,
   positional or wildcard association (§23.3). *)
Inductive PortBinding := InputValue (expr : Expr)
  | InputDefault (expr : Expr)
  | OutputValue (target : LValue) (context : OutputContext)
  | OpenOutput (reason : OpenReason)
  | RoutedClock (symbol : SymbolId) (edge : Edge).
Record PortDecl := {
  port_owner : InstanceId; port_name : string; port_type : TypeId;
  port_direction : PortDirection; port_internal : SymbolId; port_origin : Origin
}.
Record PortAssociation := {
  associated_port : PortId; association_form : AssociationForm;
  association_binding : PortBinding; association_ann : NodeAnn
}.
Inductive ConfigValue := ConcreteParameter (symbol : SymbolId) (value : TypedConstant).
(* InstanceSymbol represents one elaboration with concrete parameter values
   (§§6.20, 23.3). Cyclith keeps definition identity separate from instance identity. *)
Record InstanceEntry := {
  instance_definition : DefinitionId; instance_parent : option InstanceId;
  instance_scope : ScopeId; instance_origin : Origin; display_path : string;
  configuration : list ConfigValue;
  instance_ports : list PortId; associations : list PortAssociation;
  declarations : list SymbolId; instance_items : list Item;
  selected_children : list InstanceId; generated_scopes : list ScopeId
}.

(* Cyclith table view of the configured Slang hierarchy (module.cpp). Shared
   declarations use keys; expression and statement order stays structural. *)
Record TypedDesign := {
  type_table : FiniteTable TypeId TypeEntry; field_table : FiniteTable FieldId FieldDecl;
  symbol_table : FiniteTable SymbolId Symbol; scope_table : FiniteTable ScopeId Scope;
  definition_table : FiniteTable DefinitionId DefinitionEntry; function_table : FiniteTable FunctionId Function;
  package_table : FiniteTable PackageId Package; process_table : FiniteTable ProcessId Process;
  port_table : FiniteTable PortId PortDecl; instance_table : FiniteTable InstanceId InstanceEntry;
  design_roots : NonEmpty InstanceId
}.
