#include "mapper.hpp"
#include "slang/ast/expressions/ConversionExpression.h"
#include "slang/ast/expressions/MiscExpressions.h"
#include "slang/ast/expressions/OperatorExpressions.h"
#include "slang/ast/expressions/SelectExpressions.h"
#include <algorithm>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
namespace cyclith {
Term Mapper::target(const Expression &e, unsigned depth) {
  if (depth > 128)
    throw std::runtime_error("target depth");
  if (e.kind == ExpressionKind::MemberAccess) {
    auto &m = e.as<MemberAccessExpression>();
    type(*m.value().type);
    if (!fieldIds.count(&m.member))
      throw std::runtime_error("non-field target");
    return c("LMember", {annotation(e), target(m.value(), depth + 1),
                         id("FldId", fieldIds.at(&m.member))});
  }
  if (e.kind == ExpressionKind::NamedValue) {
    auto &s = e.as<NamedValueExpression>().symbol;
    if (!symbolIds.count(&s))
      throw std::runtime_error("unknown target");
    return c("LSymbol", {annotation(e), id("SymId", symbolIds.at(&s))});
  }
  if (e.kind == ExpressionKind::ElementSelect) {
    auto &s = e.as<ElementSelectExpression>();
    return c("LSelect", {annotation(e), target(s.value(), depth + 1),
                         c("ElementIndex", {expr(s.selector())})});
  }
  if (e.kind == ExpressionKind::RangeSelect) {
    auto &s = e.as<RangeSelectExpression>();
    auto a = annotation(e);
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
              {expr(s.left()), pos(count(s.right()))});
    return c("LSelect", {a, target(s.value(), depth + 1), sel});
  }
  if (e.kind == ExpressionKind::Concatenation) {
    std::vector<Term> xs;
    for (auto *x : e.as<ConcatenationExpression>().operands())
      xs.push_back(target(*x, depth + 1));
    Term r = c("LNil");
    for (auto i = xs.rbegin(); i != xs.rend(); ++i)
      r = c("LCons", {std::move(*i), std::move(r)});
    return c("LConcat", {annotation(e), std::move(r)});
  }
  throw std::runtime_error("unsupported recursive target");
}

Term Mapper::conversion(const ConversionExpression &v) {
  std::string k;
  switch (v.conversionKind) {
  case ConversionKind::Implicit:
    k = "CImplicit";
    break;
  case ConversionKind::Propagated:
    k = "CPropagated";
    break;
  case ConversionKind::Explicit:
    k = "CExplicit";
    break;
  default:
    throw std::runtime_error("compound conversion");
  }
  auto org = origin(v.sourceRange, false);
  return c("Build_Conversion",
           {type(*v.operand().type), type(*v.type), c(k), org});
}

Term Mapper::captured(const Expression &e, unsigned depth) {
  if (depth > 128)
    throw std::runtime_error("captured depth");
  if (e.kind == ExpressionKind::LValueReference)
    return c("CapturedOld", {type(*e.type)});
  if (e.kind == ExpressionKind::Conversion) {
    auto &v = e.as<ConversionExpression>();
    return c("CapturedConvert",
             {conversion(v), captured(v.operand(), depth + 1)});
  }
  throw std::runtime_error("compound old-value shape");
}

Term Mapper::compound(const Expression &e, unsigned depth) {
  if (depth > 128)
    throw std::runtime_error("compound depth");
  if (e.kind == ExpressionKind::Conversion) {
    auto &v = e.as<ConversionExpression>();
    return c("CompoundConvert",
             {conversion(v), compound(v.operand(), depth + 1)});
  }
  if (e.kind != ExpressionKind::BinaryOp)
    throw std::runtime_error("compound binary shape");
  auto &v = e.as<BinaryExpression>();
  // Reuse the exact operator dispatch without importing an ordinary old-value
  // read.
  static const std::map<BinaryOperator, std::string> ops = {
      {BinaryOperator::Add, "BAdd"},
      {BinaryOperator::Subtract, "BSub"},
      {BinaryOperator::Multiply, "BMul"},
      {BinaryOperator::Divide, "BDiv"},
      {BinaryOperator::Mod, "BMod"},
      {BinaryOperator::BinaryAnd, "BAnd"},
      {BinaryOperator::BinaryOr, "BOr"},
      {BinaryOperator::BinaryXor, "BXor"},
      {BinaryOperator::LogicalShiftLeft, "BShl"},
      {BinaryOperator::LogicalShiftRight, "BShr"},
      {BinaryOperator::ArithmeticShiftLeft, "BAshl"},
      {BinaryOperator::ArithmeticShiftRight, "BAshr"}};
  if (!ops.count(v.op))
    throw std::runtime_error("compound op");
  return c("CompoundBinary", {annotation(e), c(ops.at(v.op)),
                              captured(v.left()), expr(v.right())});
}
} // namespace cyclith
