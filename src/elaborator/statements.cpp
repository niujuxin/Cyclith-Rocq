#include "mapper.hpp"
#include "slang/ast/expressions/AssignmentExpressions.h"
#include "slang/ast/expressions/OperatorExpressions.h"
#include "slang/ast/statements/LoopStatements.h"
#include "slang/ast/statements/MiscStatements.h"
#include "slang/ast/symbols/BlockSymbols.h"
#include "slang/ast/symbols/VariableSymbols.h"
#include "slang/ast/types/AllTypes.h"
#include "slang/ast/types/Type.h"
#include "slang/syntax/AllSyntax.h"
#include <algorithm>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>

namespace cyclith {
Term Mapper::qualifier(UniquePriorityCheck q) {
  switch (q) {
  case UniquePriorityCheck::None:
    return c("NoQualifier");
  case UniquePriorityCheck::Unique:
    return c("Unique");
  case UniquePriorityCheck::Unique0:
    return c("UniqueZero");
  case UniquePriorityCheck::Priority:
    return c("Priority");
  }
  throw std::runtime_error("qualifier");
}

void Mapper::local(const VariableSymbol &v, size_t scope) {
  if (symbolIds.count(&v))
    return;

  if (currentOwner.tag == "FunctionOwner" &&
      v.lifetime != VariableLifetime::Automatic)
    throw std::runtime_error("static function local state");
  auto n = symbols.size();
  symbolIds[&v] = n;
  auto org = symbolOrigin(v);
  auto def =
      newDefinition(std::string(v.name), "ValueDeclarationDefinition", org);
  symbols.push_back(pair(
      id("SymId", n),
      c("Build_Symbol",
        {str(v.name), type(v.getType()), id("ScId", scope), currentOwner, def,
         c(v.lifetime == VariableLifetime::Automatic ? "LocalAutomatic"
                                                     : "MutableVariable"),
         c("NoNet"),
         c(v.lifetime == VariableLifetime::Automatic ? "AutomaticLifetime"
                                                     : "StaticLifetime"),
         none(), org})));
  scopes[scope].args[1].args[4].args.push_back(id("SymId", n));
  if (v.getInitializer() && v.lifetime == VariableLifetime::Static)
    declarationInit(v);
}

Term Mapper::stmtseq(const Statement &s, size_t scope, unsigned depth) {
  std::vector<Term> xs;
  if (s.kind == StatementKind::List)
    for (auto *p : s.as<StatementList>().list)
      xs.push_back(stmt(*p, scope, depth + 1));
  else
    xs.push_back(stmt(s, scope, depth + 1));
  Term r = c("SNil");
  for (auto i = xs.rbegin(); i != xs.rend(); ++i)
    r = c("SCons", {std::move(*i), std::move(r)});
  return r;
}

Term Mapper::stmt(const Statement &s, size_t scope, unsigned depth) {
  if (depth > 128)
    throw std::runtime_error("statement depth");
  auto range = s.sourceRange;
  // Native statement lists can have no independent range; anchor the owning
  // lexical function rather than inventing byte positions.
  if (!range.start().valid() && s.kind == StatementKind::List &&
      currentOwner.tag == "FunctionOwner")
    range = symbolRange(evaluationScope->asSymbol());
  auto an = node(range);
  if (!s.sourceRange.start().valid())
    an.args[1] = origin(range, false);
  switch (s.kind) {
  case StatementKind::Return: {
    auto &r = s.as<ReturnStatement>();
    if (currentOwner.tag != "FunctionOwner")
      throw std::runtime_error("return outside function");
    return c("SReturn", {an, r.expr ? some(expr(*r.expr)) : none()});
  }
  case StatementKind::Empty:
    return c("SNull", {an});
  case StatementKind::Block: {
    auto &b = s.as<BlockStatement>();
    if (b.blockKind != StatementBlockKind::Sequential)
      throw std::runtime_error("parallel block");
    size_t n = scopes.size();
    std::string name = b.blockSymbol ? std::string(b.blockSymbol->name) : "";
    scopes.push_back(
        pair(id("ScId", n),
             c("Build_Scope",
               {c("BlockScope"), currentOwner, some(id("ScId", scope)),
                name.empty() ? none() : some(str(name)), list(), none(),
                an.args[1]})));
    if (b.blockSymbol)
      for (auto &m : b.blockSymbol->members()) {
        if (m.kind == SymbolKind::Variable)
          local(m.as<VariableSymbol>(), n);
        else if (m.kind != SymbolKind::StatementBlock &&
                 m.kind != SymbolKind::Iterator)
          throw std::runtime_error("unsupported block declaration");
      }
    return c("SBlock",
             {an, id("ScId", n),
              name.empty() ? c("UnnamedBlock") : c("NamedBlock", {str(name)}),
              stmtseq(b.body, n, depth + 1)});
  }
  case StatementKind::List:
    return c("SBlock", {an, id("ScId", scope), c("UnnamedBlock"),
                        stmtseq(s, scope, depth + 1)});
  case StatementKind::VariableDeclaration: {
    auto &v = s.as<VariableDeclStatement>().symbol;
    local(v, scope);
    return c("SDeclare",
             {an, id("SymId", symbolIds.at(&v)),
              v.getInitializer() && v.lifetime == VariableLifetime::Automatic
                  ? some(expr(*v.getInitializer()))
                  : none()});
  }
  case StatementKind::ExpressionStatement: {
    auto &e = s.as<ExpressionStatement>().expr;
    if (e.kind == ExpressionKind::Assignment) {
      auto &a = e.as<AssignmentExpression>();
      if (a.timingControl)
        throw std::runtime_error("timed assignment unsupported");
      if (a.isNonBlocking() && a.op)
        throw std::runtime_error("compound NBA unsupported");
      auto lhs = target(a.left());
      auto rhs = a.op ? c("CompoundRhs", {compound(a.right())})
                      : c("DirectRhs", {expr(a.right())});
      return c("SAssign",
               {c("Build_Assignment",
                  {an, c(a.isNonBlocking() ? "Nonblocking" : "Blocking"), lhs,
                   rhs})});
    }
    if (e.kind == ExpressionKind::UnaryOp) {
      auto &u = e.as<UnaryExpression>();
      bool inc = u.op == UnaryOperator::Preincrement ||
                 u.op == UnaryOperator::Postincrement;
      bool dec = u.op == UnaryOperator::Predecrement ||
                 u.op == UnaryOperator::Postdecrement;
      if (inc || dec) {
        if (!u.type->isIntegral() || u.type != u.operand().type)
          throw std::runtime_error("incdec type contract");
        auto org = origin(e.sourceRange, false);
        auto ty = type(*u.type);
        auto cv = c("Build_Conversion", {ty, ty, c("CImplicit"), org});
        return c("SIncDec",
                 {an, target(u.operand()), c(inc ? "Increment" : "Decrement"),
                  c((u.op == UnaryOperator::Preincrement ||
                     u.op == UnaryOperator::Predecrement)
                        ? "PrefixWritten"
                        : "PostfixWritten"),
                  cv});
      }
    }

    throw std::runtime_error(
        "unsupported statement expression (including inc/dec)");
  }
  case StatementKind::Conditional: {
    auto &i = s.as<ConditionalStatement>();
    if (i.conditions.size() != 1 || i.conditions[0].pattern)
      throw std::runtime_error("pattern condition");
    return c("SIf",
             {an, qualifier(i.check), expr(*i.conditions[0].expr),
              stmt(i.ifTrue, scope, depth + 1),
              i.ifFalse ? some(stmt(*i.ifFalse, scope, depth + 1)) : none()});
  }
  case StatementKind::ForLoop:
  case StatementKind::ForeachLoop:
  case StatementKind::RepeatLoop:
    return loopStatement(s, an, scope, depth);
  case StatementKind::Case:
    return caseStatement(s, an, scope, depth);
  default:
    throw std::runtime_error("unsupported statement: " +
                             std::string(toString(s.kind)));
  }
}
Term Mapper::caseStatement(const Statement &statement, Term an, size_t scope,
                           unsigned depth) {
  const auto &s = statement;
  const auto &v = statement.as<CaseStatement>();
  if (v.condition != CaseStatementCondition::Normal &&
      v.condition != CaseStatementCondition::WildcardJustZ)
    throw std::runtime_error("unsupported wildcard case");
  std::vector<Term> arms;
  for (auto &g : v.items) {
    std::vector<Term> labels;
    for (auto *e : g.expressions) {
      if (v.condition == CaseStatementCondition::Normal)
        labels.push_back(c("ValueLabel", {expr(*e)}));
      else {
        auto val = staticInteger(*e);
        std::vector<Term> care, values;
        for (bitwidth_t n = 0; n < val.getBitWidth(); ++n) {
          auto b = val[int32_t(n)].toChar();
          if (b == 'x')
            throw std::runtime_error("casez X pattern not admitted");
          care.push_back(boolean(b != 'z'));
          values.push_back(boolean(b == '1'));
        }
        labels.push_back(
            c("MaskLabel",
              {c("Build_CaseMask", {pos(val.getBitWidth()), list(care),
                                    list(values), bits(val).args[0]})}));
      }
    }
    if (labels.empty())
      throw std::runtime_error("empty case labels");
    auto head = labels.front();
    labels.erase(labels.begin());
    arms.push_back(c("CACons", {node(g.expressions.front()->sourceRange),
                                ne(head, labels),
                                stmt(*g.stmt, scope, depth + 1)}));
  }
  if (v.defaultCase) {
    if (!s.syntax || s.syntax->kind != syntax::SyntaxKind::CaseStatement)
      throw std::runtime_error("case default syntax missing");
    const syntax::DefaultCaseItemSyntax *def = nullptr;
    size_t defaultPos = 0, seenItems = 0;
    for (auto *item : s.syntax->as<syntax::CaseStatementSyntax>().items) {
      if (item->kind == syntax::SyntaxKind::DefaultCaseItem) {
        if (def)
          throw std::runtime_error("duplicate default");
        def = &item->as<syntax::DefaultCaseItemSyntax>();
        defaultPos = seenItems;
      } else if (item->kind == syntax::SyntaxKind::StandardCaseItem) {
        ++seenItems;
      }
    }
    if (!def)
      throw std::runtime_error("default source mapping");
    if (seenItems != arms.size())
      throw std::runtime_error("case item count mismatch");
    arms.insert(arms.begin() + defaultPos,
                c("CADefault", {node(def->sourceRange()),
                                stmt(*v.defaultCase, scope, depth + 1)}));
  }
  Term seq = c("CANil");
  for (auto i = arms.rbegin(); i != arms.rend(); ++i) {
    i->args.push_back(std::move(seq));
    seq = std::move(*i);
  }
  return c("SCase",
           {an,
            c(v.condition == CaseStatementCondition::Normal ? "ExactCase"
                                                            : "StaticCaseZ"),
            qualifier(v.check), expr(v.expr), seq});
}

Term Mapper::loopStatement(const Statement &s, Term an, size_t parent,
                           unsigned depth) {
  if (s.kind == StatementKind::RepeatLoop) {
    auto &r = s.as<RepeatLoopStatement>();
    return c("SRepeat", {an, expr(r.count), stmt(r.body, parent, depth + 1)});
  }
  auto scope = s.kind == StatementKind::ForLoop ? parent : scopes.size();
  if (s.kind != StatementKind::ForLoop)
    scopes.push_back(pair(id("ScId", scope),
                          c("Build_Scope", {c("BlockScope"), currentOwner,
                                            some(id("ScId", parent)), none(),
                                            list(), none(), an.args[1]})));
  auto sequence = [](std::vector<Term> xs) {
    Term result = c("SNil");
    for (auto i = xs.rbegin(); i != xs.rend(); ++i)
      result = c("SCons", {std::move(*i), std::move(result)});
    return result;
  };
  auto effect = [&](const Expression &e) {
    ExpressionStatement st(e, e.sourceRange);
    return stmt(st, scope, depth + 1);
  };
  if (s.kind == StatementKind::ForLoop) {
    auto &f = s.as<ForLoopStatement>();
    std::vector<Term> init, step;
    // Slang v9.1 Statement.cpp:396,508 and LoopStatements.cpp:118–130:
    // loopVars names declarations already executed in the implicit block.
    // Only expression initializers execute in the ForLoopStatement itself.
    for (auto *e : f.initializers)
      init.push_back(effect(*e));
    auto condition = f.stopExpr ? some(expr(*f.stopExpr)) : none();
    for (auto *e : f.steps)
      step.push_back(effect(*e));
    auto body = stmt(f.body, scope, depth + 1);
    return c("SFor", {an, id("ScId", scope), sequence(init), condition,
                      sequence(step), body});
  }
  auto &f = s.as<ForeachLoopStatement>();
  std::vector<Term> dims;
  const Type *dim = f.arrayRef.type;
  for (auto &d : f.loopDims) {
    if (!d.range)
      throw std::runtime_error("dynamic foreach dimension");
    Term iterator = none();
    if (d.loopVar) {
      auto &v = *d.loopVar;
      auto n = symbols.size();
      symbolIds[&v] = n;
      auto org = symbolOrigin(v);
      auto def =
          newDefinition(std::string(v.name), "ValueDeclarationDefinition", org);
      symbols.push_back(pair(
          id("SymId", n),
          c("Build_Symbol", {str(v.name), type(v.getType()), id("ScId", scope),
                             currentOwner, def, c("LocalAutomatic"), c("NoNet"),
                             c("AutomaticLifetime"), none(), org})));
      scopes[scope].args[1].args[4].args.push_back(id("SymId", n));
      iterator = some(id("SymId", n));
    }
    dims.push_back(
        c("Build_ForeachDim",
          {c("Build_DeclRange", {z(d.range->left), z(d.range->right)}),
           iterator, type(*dim)}));
    auto &t = dim->getCanonicalType();
    if (t.kind == SymbolKind::FixedSizeUnpackedArrayType)
      dim = &t.as<FixedSizeUnpackedArrayType>().elementType;
    else if (t.kind == SymbolKind::PackedArrayType)
      dim = &t.as<PackedArrayType>().elementType;
    else
      throw std::runtime_error("foreach non-array dimension");
  }
  auto array = expr(f.arrayRef);
  auto body = stmt(f.body, scope, depth + 1);
  return c("SForeach", {an, id("ScId", scope), array, list(dims), body});
}
} // namespace cyclith
