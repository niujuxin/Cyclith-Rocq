#include "mapper.hpp"
#include "slang/ast/expressions/AssignmentExpressions.h"
#include "slang/ast/expressions/CallExpression.h"
#include "slang/ast/expressions/ConversionExpression.h"
#include "slang/ast/expressions/LiteralExpressions.h"
#include "slang/ast/expressions/MiscExpressions.h"
#include "slang/ast/expressions/OperatorExpressions.h"
#include "slang/ast/expressions/SelectExpressions.h"
#include "slang/ast/symbols/VariableSymbols.h"
#include "slang/ast/types/AllTypes.h"
#include <algorithm>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>

namespace cyclith {
Term Mapper::seq(const std::vector<Term> &xs) {
  Term r = c("ENil");
  for (auto i = xs.rbegin(); i != xs.rend(); ++i)
    r = c("ECons", {*i, std::move(r)});
  return r;
}

Term Mapper::expr(const Expression &e, unsigned depth) {
  if (depth > 128)
    throw std::runtime_error("resource: expression depth");
  auto an = annotation(e);
  auto recurse = [&](const Expression &x) { return expr(x, depth + 1); };
  switch (e.kind) {
  case ExpressionKind::MemberAccess: {
    auto &m = e.as<MemberAccessExpression>();
    type(*m.value().type);
    if (!fieldIds.count(&m.member))
      throw std::runtime_error("non-field member access");
    return c("EMember",
             {an, recurse(m.value()), id("FldId", fieldIds.at(&m.member))});
  }
  case ExpressionKind::SimpleAssignmentPattern:
  case ExpressionKind::StructuredAssignmentPattern:
  case ExpressionKind::ReplicatedAssignmentPattern:
    return aggregate(e, an);
  case ExpressionKind::NamedValue: {
    auto &s = e.as<NamedValueExpression>().symbol;
    auto f = symbolIds.find(&s);
    if (f == symbolIds.end())
      throw std::runtime_error("unbound value reference");
    return c("ERead", {an, id("SymId", f->second)});
  }
  case ExpressionKind::IntegerLiteral:
    return constant(e, e.as<IntegerLiteral>().getValue(), an);
  case ExpressionKind::UnbasedUnsizedIntegerLiteral:
    return constant(e, e.as<UnbasedUnsizedIntegerLiteral>().getValue(), an);
  case ExpressionKind::StringLiteral: {
    if (!e.type->isIntegral())
      throw std::runtime_error("unsupported non-integral string literal");
    const auto &v = e.as<StringLiteral>().getIntValue();
    if (!v.isInteger())
      throw std::runtime_error("non-integer string literal value");
    return constant(e, v.integer(), an);
  }
  case ExpressionKind::Conversion: {
    auto &v = e.as<ConversionExpression>();
    std::string kind;
    switch (v.conversionKind) {
    case ConversionKind::Implicit:
      kind = "CImplicit";
      break;
    case ConversionKind::Propagated:
      kind = "CPropagated";
      break;
    case ConversionKind::Explicit:
      kind = "CExplicit";
      break;
    case ConversionKind::BitstreamCast:
      kind = "CBitstream";
      break;
    default:
      throw std::runtime_error("unsupported conversion");
    }
    return c("EConvert",
             {an,
              c("Build_Conversion", {type(*v.operand().type), type(*e.type),
                                     c(kind), an.args[0].args[1]}),
              recurse(v.operand())});
  }
  case ExpressionKind::UnaryOp: {
    auto &u = e.as<UnaryExpression>();
    static const std::map<UnaryOperator, std::string> ops = {
        {UnaryOperator::Plus, "UPlus"},
        {UnaryOperator::Minus, "UNeg"},
        {UnaryOperator::BitwiseNot, "UBitNot"},
        {UnaryOperator::LogicalNot, "ULogicalNot"},
        {UnaryOperator::BitwiseAnd, "URedAnd"},
        {UnaryOperator::BitwiseNand, "URedNand"},
        {UnaryOperator::BitwiseOr, "URedOr"},
        {UnaryOperator::BitwiseNor, "URedNor"},
        {UnaryOperator::BitwiseXor, "URedXor"},
        {UnaryOperator::BitwiseXnor, "URedXnor"}};
    auto f = ops.find(u.op);
    if (f == ops.end())
      throw std::runtime_error("unsupported unary/effectful expression");
    return c("EUnary", {an, c(f->second), recurse(u.operand())});
  }
  case ExpressionKind::BinaryOp: {
    auto &b = e.as<BinaryExpression>();
    static const std::map<BinaryOperator, std::string> ops = {
        {BinaryOperator::Add, "BAdd"},
        {BinaryOperator::Subtract, "BSub"},
        {BinaryOperator::Multiply, "BMul"},
        {BinaryOperator::Divide, "BDiv"},
        {BinaryOperator::Mod, "BMod"},
        {BinaryOperator::BinaryAnd, "BAnd"},
        {BinaryOperator::BinaryOr, "BOr"},
        {BinaryOperator::BinaryXor, "BXor"},
        {BinaryOperator::BinaryXnor, "BXnor"},
        {BinaryOperator::Equality, "BEq"},
        {BinaryOperator::Inequality, "BNe"},
        {BinaryOperator::LessThan, "BLt"},
        {BinaryOperator::LessThanEqual, "BLe"},
        {BinaryOperator::GreaterThan, "BGt"},
        {BinaryOperator::GreaterThanEqual, "BGe"},
        {BinaryOperator::LogicalAnd, "BLogicalAnd"},
        {BinaryOperator::LogicalOr, "BLogicalOr"},
        {BinaryOperator::LogicalShiftLeft, "BShl"},
        {BinaryOperator::LogicalShiftRight, "BShr"},
        {BinaryOperator::ArithmeticShiftLeft, "BAshl"},
        {BinaryOperator::ArithmeticShiftRight, "BAshr"}};
    auto f = ops.find(b.op);
    if (f == ops.end())
      throw std::runtime_error("unsupported binary");
    return c("EBinary",
             {an, c(f->second), recurse(b.left()), recurse(b.right())});
  }
  case ExpressionKind::ConditionalOp: {
    auto &q = e.as<ConditionalExpression>();
    if (q.conditions.size() != 1 || q.conditions[0].pattern)
      throw std::runtime_error("unsupported conditional pattern");
    return c("EConditional", {an, recurse(*q.conditions[0].expr),
                              recurse(q.left()), recurse(q.right())});
  }
  case ExpressionKind::Concatenation: {
    std::vector<Term> xs;
    for (auto *p : e.as<ConcatenationExpression>().operands()) {
      if (p->kind == ExpressionKind::Replication && p->type->isVoid()) {
        if (count(p->as<ReplicationExpression>().count()) != 0)
          throw std::runtime_error("void replication with non-zero count");
        continue;
      }
      xs.push_back(recurse(*p));
    }
    if (xs.empty())
      throw std::runtime_error("empty concatenation");
    return c("EConcat", {an, seq(xs)});
  }
  case ExpressionKind::Replication: {
    auto &r = e.as<ReplicationExpression>();
    return c("EReplicate",
             {an, num(count(r.count())), recurse(r.concat())});
  }
  case ExpressionKind::ElementSelect: {
    auto &s = e.as<ElementSelectExpression>();
    return c("ESelect", {an, recurse(s.value()),
                         c("ElementIndex", {recurse(s.selector())})});
  }
  case ExpressionKind::RangeSelect: {
    auto &s = e.as<RangeSelectExpression>();
    Term sel;
    if (s.getSelectionKind() == RangeSelectionKind::Simple) {
      auto l = staticInteger(s.left()).as<int32_t>(),
           r = staticInteger(s.right()).as<int32_t>();
      if (!l || !r)
        throw std::runtime_error("range bounds");
      sel = c("FixedPart", {c("Build_DeclRange", {z(*l), z(*r)})});
    } else
      sel = c(s.getSelectionKind() == RangeSelectionKind::IndexedUp
                  ? "IndexedPartUp"
                  : "IndexedPartDown",
              {recurse(s.left()), pos(count(s.right()))});
    return c("ESelect", {an, recurse(s.value()), sel});
  }
  case ExpressionKind::Call: {
    auto &call = e.as<CallExpression>();
    if (call.isSystemCall())
      return query(e, an);
    if (call.thisClass())
      throw std::runtime_error("method call");
    auto *f = std::get<const SubroutineSymbol *>(call.subroutine);
    auto fid = function(*f);
    std::vector<Term> args;
    for (auto *a : call.arguments())
      args.push_back(recurse(*a));
    return c("ECall", {an, id("FnId", fid), seq(args)});
  }

  default:
    throw std::runtime_error("unsupported expression: " +
                             std::string(toString(e.kind)));
  }
}

Term Mapper::query(const Expression &e, Term an) {
  auto &call = e.as<CallExpression>();
  auto name = call.getSubroutineName();
  auto args = call.arguments();
  if (!call.isSystemCall() || args.empty() || args.size() > 2)
    throw std::runtime_error("unsupported function call");
  static const std::map<std::string, std::string> values = {
      {"$signed", "SigningSigned"},
      {"$unsigned", "SigningUnsigned"},
      {"$countones", "CountOnes"},
      {"$onehot", "OneHot"},
      {"$onehot0", "OneHotZero"}};
  auto v = values.find(std::string(name));
  if (v != values.end() && args.size() == 1)
    return c("EBuiltinValue", {an, c(v->second), expr(*args[0])});
  static const std::set<std::string> queries = {
      "$bits", "$clog2", "$dimensions", "$unpacked_dimensions", "$size",
      "$left", "$right", "$high", "$low", "$increment"};
  if (!queries.count(std::string(name)))
    throw std::runtime_error("unsupported static query");
  auto result = staticInteger(e);
  auto value = c("Build_TypedConstant", {type(*e.type), bits(result)});
  return c("EConstant", {an, value});
}

Term Mapper::aggregate(const Expression &e, Term ann) {
  auto ty = type(*e.type);
  auto &t = e.type->getCanonicalType();
  std::vector<Term> slots, values;
  std::string form;
  uint64_t copies = 1;
  const AssignmentPatternExpressionBase *pat = nullptr;
  if (e.kind == ExpressionKind::SimpleAssignmentPattern) {
    form = "PositionalPattern";
    pat = &e.as<SimpleAssignmentPatternExpression>();
  } else if (e.kind == ExpressionKind::StructuredAssignmentPattern) {
    form = "StructuredPattern";
    auto &p = e.as<StructuredAssignmentPatternExpression>();
    pat = &p;
  } else {
    form = "ReplicatedPattern";
    auto &p = e.as<ReplicatedAssignmentPatternExpression>();
    pat = &p;
    copies = count(p.count());
  }
  bool reverseGroup = false;
  if (t.kind == SymbolKind::PackedStructType)
    for (auto &f : t.as<PackedStructType>().membersOfType<FieldSymbol>())
      slots.push_back(c("PackedFieldSlot", {id("FldId", fieldIds.at(&f))}));
  else if (t.kind == SymbolKind::FixedSizeUnpackedArrayType ||
           t.kind == SymbolKind::PackedArrayType) {
    auto r = t.kind == SymbolKind::FixedSizeUnpackedArrayType
                 ? t.as<FixedSizeUnpackedArrayType>().range
                 : t.as<PackedArrayType>().range;
    if (r.width() > 4096)
      throw std::runtime_error("pattern size");
    for (int64_t i = 0; i < r.width(); ++i)
      slots.push_back(c("ArrayElementSlot",
                        {z(int64_t(r.left) + (r.isLittleEndian() ? -i : i))}));
    // Slang v9.1 StructuredAssignmentPatternExpression::forFixedArray fills
    // elements() in ascending (lower..upper) order even for descending ranges.
    if (e.kind == ExpressionKind::StructuredAssignmentPattern &&
        r.isLittleEndian())
      reverseGroup = true;
  } else
    throw std::runtime_error("unsupported pattern type");
  // Slang exposes the repeated group once. Placement and execution require
  // one expression per slot, in group order, with fresh occurrence IDs.
  auto group = pat->elements();
  if (group.empty() || copies > slots.size() || group.size() * copies != slots.size())
    throw std::runtime_error("pattern placement cardinality " + form);
  for (uint64_t i = 0; i < copies; ++i) {
    if (reverseGroup) {
      for (auto it = group.rbegin(); it != group.rend(); ++it)
        values.push_back(expr(**it));
    } else {
      for (auto *x : group)
        values.push_back(expr(*x));
    }
  }
  auto placement = c("Build_AggregatePlacement", {ty, list(slots)});
  return c("EAggregate", {ann, c(form), placement, seq(values)});
}
} // namespace cyclith
