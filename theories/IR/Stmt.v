Require Export Cyclith.IR.Expr.

(* IEEE 1800-2023 §§12.4–12.5; ConditionalStatement and CaseStatement.
   A static casez mask retains wildcard positions before two-state evaluation. *)
Inductive Qualifier := NoQualifier | Unique | UniqueZero | Priority.
Inductive CaseMode := ExactCase | StaticCaseZ.
Record CaseMask := {
  mask_width : positive; care_bits : list bool; value_bits : list bool;
  original_case_bits : list StaticBit
}.
Inductive CaseLabel := ValueLabel (expr : Expr) | MaskLabel (mask : CaseMask).
Inductive BlockName := UnnamedBlock | NamedBlock (name : string).
Record ForeachDim := {
  foreach_range : DeclRange; iterator_symbol : option SymbolId; foreach_dimension_type : TypeId
}.
(* statements.cpp maps Slang BlockStatement, ConditionalStatement, CaseStatement
   and loop statements (§12.7). Cyclith preserves a written null branch separately
   from an absent else, and the position of default despite its fallback role. *)
Inductive Stmt := SNull (ann : NodeAnn)
  | SBlock (ann : NodeAnn) (scope : ScopeId) (name : BlockName) (body : StmtSeq)
  | SDeclare (ann : NodeAnn) (symbol : SymbolId) (initializer : option Expr)
  | SAssign (assignment : Assignment)
  | SIncDec (ann : NodeAnn) (target : LValue) (op : IncDec) (form : UpdateForm) (conversion : Conversion)
  | SIf (ann : NodeAnn) (qualifier : Qualifier) (cond : Expr) (then_branch : Stmt) (else_branch : option Stmt)
  | SCase (ann : NodeAnn) (mode : CaseMode) (qualifier : Qualifier) (selector : Expr) (arms : CaseArmSeq)
  | SFor (ann : NodeAnn) (scope : ScopeId) (init : StmtSeq) (cond : option Expr) (step : StmtSeq) (body : Stmt)
  | SForeach (ann : NodeAnn) (scope : ScopeId) (array : Expr) (dimensions : list ForeachDim) (body : Stmt)
  | SRepeat (ann : NodeAnn) (count : Expr) (body : Stmt)
  | SReturn (ann : NodeAnn) (value : option Expr)
with StmtSeq := SNil : StmtSeq | SCons (head : Stmt) (tail : StmtSeq)
with CaseArmSeq := CANil : CaseArmSeq
  | CACons (ann : NodeAnn) (labels : NonEmpty CaseLabel) (body : Stmt) (tail : CaseArmSeq)
  | CADefault (ann : NodeAnn) (body : Stmt) (tail : CaseArmSeq).
Scheme Stmt_mut := Induction for Stmt Sort Prop
with StmtSeq_mut := Induction for StmtSeq Sort Prop
with CaseArmSeq_mut := Induction for CaseArmSeq Sort Prop.
Combined Scheme Stmt_all_ind from Stmt_mut, StmtSeq_mut, CaseArmSeq_mut.

(* Slang ProceduralBlockSymbol identifies the procedure (§9.2). processes.cpp
   separates a TimedStatement control from its body. ImplicitEventControl is
   not always_comb: only the latter runs automatically at time zero (§9.2.2.2). *)
Inductive ProcessKeyword := AlwaysComb | AlwaysImplicitStar | AlwaysImplicitParenStar | AlwaysFF | AlwaysEdge | InitialProcess.
Inductive Edge := Rising | Falling.
(* SignalEventControl and EventListControl (§9.4.2) describe edges, not
   whether an edge denotes a clock or an asynchronous reset. *)
Record EdgeEvent := { event_symbol : SymbolId; event_edge : Edge; event_origin : Origin }.
Inductive Trigger := CombinationalTrigger | ClockTrigger (symbol : SymbolId) (edge : Edge) (origin : Origin)
  | ExplicitEvents (events : NonEmpty EdgeEvent) | InitialTrigger.
Record Process := {
  process_owner : InstanceId; process_scope : ScopeId; process_keyword : ProcessKeyword;
  process_trigger : Trigger; process_body : Stmt; process_ann : NodeAnn
}.
(* A ContinuousAssignSymbol (§10.3) drives continuously even though its
   assignment uses the same Slang AssignmentExpression as procedural writes. *)
Record Continuous := {
  continuous_target : LValue; continuous_value : Expr; continuous_ann : NodeAnn
}.
(* Static declaration initialization is distinct from a procedural assignment. *)
Record DeclarationInitialization := {
  initialized_symbol : SymbolId; initialization_value : Expr; initialization_ann : NodeAnn
}.
Inductive Item := ContinuousItem (continuous : Continuous) | ProcessItem (process_id : ProcessId)
  | DeclarationInitItem (initialization : DeclarationInitialization).
