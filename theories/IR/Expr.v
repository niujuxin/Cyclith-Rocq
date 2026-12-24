Require Export Cyclith.IR.Type.

(* IEEE 1800-2023 §11; expressions.cpp maps Slang UnaryExpression and
   BinaryExpression operators. Stateful ++ and -- are statement updates. *)
Inductive UnaryOp := UPlus | UNeg | UBitNot | ULogicalNot
  | URedAnd | URedNand | URedOr | URedNor | URedXor | URedXnor.
Inductive BinaryOp := BAdd | BSub | BMul | BDiv | BMod | BAnd | BOr | BXor | BXnor
  | BEq | BNe | BLt | BLe | BGt | BGe | BLogicalAnd | BLogicalOr | BShl | BShr | BAshr | BAshl.
(* Slang ConversionExpression records both written casts and conversions
   introduced by assignment context or operand propagation (§10.8, §§11.6–11.8).
   Their position determines whether a carry is lost before widening. *)
Inductive ConversionKind := CImplicit | CPropagated | CExplicit | CBitstream.
Record Conversion := {
  conversion_from : TypeId; conversion_to : TypeId; conversion_kind : ConversionKind;
  conversion_origin : Origin
}.
Inductive BuiltinValueOp := CountOnes | OneHot | OneHotZero | SigningSigned | SigningUnsigned.
(* Assignment patterns (§10.9): Slang resolves simple, structured and replicated
   patterns. Cyclith records destination slots separately from written keys, since
   a default key can supply several elements. *)
Inductive PatternForm := PositionalPattern | StructuredPattern | ReplicatedPattern.
Inductive AggregateSlot := PackedFieldSlot (field : FieldId)
  | ArrayElementSlot (index : Z).
Record AggregatePlacement := {
  placement_type : TypeId; placement_slots : list AggregateSlot
}.

(* Read-only syntax: no assignment, increment, timing, or hole constructor. *)
(* Slang NamedValueExpression refers to a resolved symbol. CallExpression covers
   both system calls and SubroutineSymbol calls (§13.4). Cyclith separates operands
   from selection paths and gives both structural induction principles. *)
Inductive Expr := EConstant (ann : ExprAnn) (constant : TypedConstant)
  | ERead (ann : ExprAnn) (symbol : SymbolId)
  | EConvert (ann : ExprAnn) (conversion : Conversion) (operand : Expr)
  | EUnary (ann : ExprAnn) (op : UnaryOp) (operand : Expr)
  | EBinary (ann : ExprAnn) (op : BinaryOp) (lhs : Expr) (rhs : Expr)
  | EConditional (ann : ExprAnn) (cond : Expr) (if_true : Expr) (if_false : Expr)
  | EConcat (ann : ExprAnn) (operands : ExprSeq)
  | EReplicate (ann : ExprAnn) (count : N) (operand : Expr)
  | ESelect (ann : ExprAnn) (base : Expr) (selection : Selection)
  | EMember (ann : ExprAnn) (base : Expr) (field : FieldId)
  | ECall (ann : ExprAnn) (function_id : FunctionId) (arguments : ExprSeq)
  | EBuiltinValue (ann : ExprAnn) (op : BuiltinValueOp) (operand : Expr)
  | EAggregate (ann : ExprAnn) (form : PatternForm) (placement : AggregatePlacement) (elements : ExprSeq)
with ExprSeq := ENil : ExprSeq | ECons (head : Expr) (tail : ExprSeq)
with Selection := ElementIndex (index : Expr)
  | FixedPart (bounds : DeclRange)
  | IndexedPartUp (base : Expr) (width : positive)
  | IndexedPartDown (base : Expr) (width : positive).

Scheme Expr_mut := Induction for Expr Sort Prop
with ExprSeq_mut := Induction for ExprSeq Sort Prop
with Selection_mut := Induction for Selection Sort Prop.
Combined Scheme Expr_all_ind from Expr_mut, ExprSeq_mut, Selection_mut.

(* Assignment targets (§§10.3–10.4, 11.5) reuse Slang expression classes.
   targets.cpp interprets ElementSelectExpression, RangeSelectExpression,
   MemberAccessExpression and ConcatenationExpression as writable locations;
   index expressions remain reads, even for a nonblocking write (§4.9.4). *)
Inductive LValue := LSymbol (ann : ExprAnn) (symbol : SymbolId)
  | LSelect (ann : ExprAnn) (base : LValue) (selection : Selection)
  | LMember (ann : ExprAnn) (base : LValue) (field : FieldId)
  | LConcat (ann : ExprAnn) (targets : LValueSeq)
with LValueSeq := LNil : LValueSeq | LCons (head : LValue) (tail : LValueSeq).
Scheme LValue_mut := Induction for LValue Sort Prop
with LValueSeq_mut := Induction for LValueSeq Sort Prop.
Combined Scheme LValue_all_ind from LValue_mut, LValueSeq_mut.

(* For a[i] += b, Slang uses ExpressionKind::LValueReference inside the
   BinaryExpression. Cyclith makes this a single hole for the captured old value
   so the target need not be evaluated twice (targets.cpp). *)
Inductive CapturedInput := CapturedOld (ty : TypeId)
  | CapturedConvert (conversion : Conversion) (operand : CapturedInput).
Inductive CompoundContext :=
  CompoundBinary (ann : ExprAnn) (op : BinaryOp) (lhs : CapturedInput) (rhs : Expr)
  | CompoundConvert (conversion : Conversion) (operand : CompoundContext).
Inductive AssignRhs := DirectRhs (expr : Expr)
  | CompoundRhs (context : CompoundContext).
Inductive AssignKind := Blocking | Nonblocking.
Inductive IncDec := Increment | Decrement.
Inductive UpdateForm := PrefixWritten | PostfixWritten.
Record Assignment := {
  assignment_ann : NodeAnn; assignment_kind : AssignKind;
  assignment_target : LValue; assignment_rhs : AssignRhs
}.
