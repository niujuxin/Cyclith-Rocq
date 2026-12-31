#include "mapper.hpp"
#include "slang/ast/EvalContext.h"
#include "slang/ast/TimingControl.h"
#include "slang/ast/expressions/MiscExpressions.h"
#include "slang/ast/statements/ConditionalStatements.h"
#include "slang/ast/statements/MiscStatements.h"
#include "slang/ast/symbols/BlockSymbols.h"
#include "slang/ast/symbols/VariableSymbols.h"
#include "slang/ast/types/Type.h"
#include "slang/syntax/AllSyntax.h"
#include <algorithm>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
namespace cyclith {
void Mapper::declarationInit(const VariableSymbol &v) {
  if (!v.getInitializer())
    return;
  items.push_back(c("DeclarationInitItem",
                    {c("Build_DeclarationInitialization",
                       {id("SymId", symbolIds.at(&v)),
                        expr(*v.getInitializer()), node(symbolRange(v))})}));
}

void Mapper::events(const TimingControl &t, std::vector<Term> &out,
                    unsigned depth) {
  if (depth > 64 || out.size() > 64)
    throw std::runtime_error("event list resource limit");
  if (t.kind == TimingControlKind::EventList) {
    for (auto *e : t.as<EventListControl>().events)
      events(*e, out, depth + 1);
    return;
  }
  if (t.kind != TimingControlKind::SignalEvent)
    throw std::runtime_error("unsupported event control");
  auto &e = t.as<SignalEventControl>();
  if (e.iffCondition ||
      (e.edge != EdgeKind::PosEdge && e.edge != EdgeKind::NegEdge) ||
      e.expr.kind != ExpressionKind::NamedValue ||
      e.expr.type->getBitWidth() != 1)
    throw std::runtime_error("edge event requires scalar named value, no iff");
  auto &sym = e.expr.as<NamedValueExpression>().symbol;
  if (!symbolIds.count(&sym))
    throw std::runtime_error("unbound event symbol");
  out.push_back(c("Build_EdgeEvent",
                  {id("SymId", symbolIds.at(&sym)),
                   c(e.edge == EdgeKind::PosEdge ? "Rising" : "Falling"),
                   origin(t.sourceRange, true)}));
}

bool Mapper::isStaticNoOpInitial(const Statement &s, unsigned depth) {
  if (depth > 64)
    return false;
  switch (s.kind) {
  case StatementKind::Empty:
    return true;
  case StatementKind::List: {
    for (auto *child : s.as<StatementList>().list)
      if (!isStaticNoOpInitial(*child, depth + 1))
        return false;
    return true;
  }
  case StatementKind::Block: {
    auto &b = s.as<BlockStatement>();
    return b.blockKind == StatementBlockKind::Sequential &&
           isStaticNoOpInitial(b.body, depth + 1);
  }
  case StatementKind::Conditional: {
    auto &c = s.as<ConditionalStatement>();
    if (c.check != UniquePriorityCheck::None || c.conditions.size() != 1 ||
        c.conditions[0].pattern || !c.conditions[0].expr)
      return false;
    rejectSlangV91DescendingIndexedPattern(c.conditions[0].expr);
    EvalContext ctx(ASTContext(*evaluationScope, LookupLocation::max));
    auto v = c.conditions[0].expr->eval(ctx);
    if (!ctx.getAllDiagnostics().empty() || !v.isInteger() ||
        v.integer().hasUnknown())
      return false;
    if (v.isTrue())
      return isStaticNoOpInitial(c.ifTrue, depth + 1);
    if (v.isFalse())
      return c.ifFalse ? isStaticNoOpInitial(*c.ifFalse, depth + 1) : true;
    return false;
  }
  default:
    return false;
  }
}

void Mapper::process(const ProceduralBlockSymbol &p) {
  auto *body = &p.getBody();
  std::string key;
  Term trigger;
  if (p.procedureKind == ProceduralBlockKind::Initial) {
    if (isStaticNoOpInitial(*body))
      return;
    key = "InitialProcess";
    trigger = c("InitialTrigger");
  } else if (p.procedureKind == ProceduralBlockKind::AlwaysComb) {
    key = "AlwaysComb";
    trigger = c("CombinationalTrigger");
  } else if ((p.procedureKind == ProceduralBlockKind::Always ||
              p.procedureKind == ProceduralBlockKind::AlwaysFF) &&
             body->kind == StatementKind::Timed) {
    auto &t = body->as<TimedStatement>();
    if (t.timing.kind == TimingControlKind::ImplicitEvent &&
        p.procedureKind == ProceduralBlockKind::Always) {
      key = "AlwaysImplicitStar";
      trigger = c("CombinationalTrigger");
      if (!t.timing.syntax ||
          t.timing.syntax->kind != syntax::SyntaxKind::ImplicitEventControl)
        throw std::runtime_error("wildcard timing syntax");
      if (t.timing.syntax->as<syntax::ImplicitEventControlSyntax>()
              .openParen.valid())
        key = "AlwaysImplicitParenStar";
    } else {
      key = p.procedureKind == ProceduralBlockKind::AlwaysFF ? "AlwaysFF"
                                                             : "AlwaysEdge";
      std::vector<Term> es;
      events(t.timing, es);
      if (es.empty())
        throw std::runtime_error("empty events");
      auto first = es.front();
      es.erase(es.begin());
      trigger = c("ExplicitEvents", {ne(first, es)});
    }
    body = &t.stmt;
  } else
    throw std::runtime_error("unsupported process kind");
  auto n = processes.size();
  auto b = stmt(*body, currentScope);
  processes.push_back(pair(
      id("ProcId", n), c("Build_Process", {id("InstId", currentInstance),
                                           id("ScId", currentScope), c(key),
                                           trigger, b, node(symbolRange(p))})));
  items.push_back(c("ProcessItem", {id("ProcId", n)}));
}
} // namespace cyclith
