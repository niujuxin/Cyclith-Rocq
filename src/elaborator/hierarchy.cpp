#include "mapper.hpp"
#include "slang/ast/expressions/AssignmentExpressions.h"
#include "slang/ast/expressions/ConversionExpression.h"
#include "slang/ast/symbols/BlockSymbols.h"
#include "slang/ast/symbols/InstanceSymbols.h"
#include "slang/ast/symbols/PortSymbols.h"
#include "slang/ast/types/Type.h"
#include "slang/syntax/AllSyntax.h"
#include <stdexcept>
namespace cyclith {
namespace {
std::pair<Term, Term> buildOutputContext(Mapper &m, const Expression &e,
                                         const Type &childType, size_t child) {
  if (e.kind == ExpressionKind::EmptyArgument) {
    if (!e.type->isEquivalent(childType))
      throw std::runtime_error("output hole type");
    auto childTy = id("TyId", m.instanceTypes.at(child).at(&childType));
    return {c("ChildResult", {childTy}), childTy};
  }
  if (e.kind == ExpressionKind::Conversion) {
    auto &v = e.as<ConversionExpression>();
    auto [inner, innerTy] = buildOutputContext(m, v.operand(), childType, child);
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
    auto toTy = m.type(*v.type);
    auto org = m.origin(v.sourceRange, false);
    auto conv = c("Build_Conversion", {innerTy, toTy, c(k), org});
    return {c("OutputConvert", {conv, inner}), toTy};
  }
  throw std::runtime_error("unsupported output conversion spine");
}
} // namespace

Term Mapper::outputContext(const Expression &e, const Type &childType) {
  if (e.kind == ExpressionKind::EmptyArgument) {
    if (!e.type->isEquivalent(childType))
      throw std::runtime_error("output hole type");
    return c("ChildResult", {type(childType)});
  }
  if (e.kind == ExpressionKind::Conversion) {
    auto &v = e.as<ConversionExpression>();
    return c("OutputConvert",
             {conversion(v), outputContext(v.operand(), childType)});
  }
  throw std::runtime_error("unsupported output conversion spine");
}
void Mapper::connections(const InstanceSymbol &native, size_t child) {
  auto *syntax = native.getSyntax();
  if (!syntax || syntax->kind != syntax::SyntaxKind::HierarchicalInstance)
    throw std::runtime_error("instance source");
  auto &syn = syntax->as<syntax::HierarchicalInstanceSyntax>();
  std::vector<const syntax::PortConnectionSyntax *> ordered;
  std::map<std::string, const syntax::NamedPortConnectionSyntax *> named;
  bool wildcard = false;
  SourceRange wildcardRange;
  for (auto *p : syn.connections) {
    if (p->kind == syntax::SyntaxKind::NamedPortConnection) {
      auto &n = p->as<syntax::NamedPortConnectionSyntax>();
      named[std::string(n.name.valueText())] = &n;
    } else if (p->kind == syntax::SyntaxKind::WildcardPortConnection) {
      wildcard = true;
      wildcardRange = p->sourceRange();
    } else
      ordered.push_back(p);
  }
  std::vector<Term> assocs;
  size_t ordinal = 0;
  auto &inst = instances[child].args[1];
  for (auto *p : native.body.getPortList()) {
    auto &port = p->as<PortSymbol>();
    auto *conn = native.getPortConnection(port);
    auto *e = conn ? conn->getExpression() : nullptr;
    auto pid = inst.args[6].args.at(ordinal);
    std::string form = "Positional";
    bool open = false;
    SourceRange range = syntax->sourceRange();
    if (named.count(std::string(port.name))) {
      auto *n = named.at(std::string(port.name));
      form = n->openParen.valid() ? "Named" : "NamedShorthand";
      open = n->openParen.valid() && !n->expr;
      range = n->sourceRange();
    } else if (wildcard) {
      form = "Wildcard";
      range = wildcardRange;
    } else if (!named.empty())
      form = "Named";
    else if (ordinal < ordered.size()) {
      auto *p = ordered[ordinal];
      range = p->sourceRange();
      open = p->kind == syntax::SyntaxKind::EmptyPortConnection;
    }
    Term binding;
    if (!e) {
      if (port.direction != ArgumentDirection::Out)
        throw std::runtime_error("unconnected input without default");
      binding =
          c("OpenOutput", {c(open ? "ExplicitOpen" : "OmittedAssociation")});
    } else if (port.direction == ArgumentDirection::In) {
      if (e == port.getInitializer()) {
        auto parentSymbols = symbolIds;
        auto parentTypes = typeIds;
        auto parentFields = fieldIds;
        auto parentInstance = currentInstance;
        auto parentOwner = currentOwner;
        auto parentScope = currentScope;
        auto parentEval = evaluationScope;
        symbolIds = instanceSymbols.at(child);
        typeIds = instanceTypes.at(child);
        fieldIds = instanceFields.at(child);
        currentInstance = child;
        currentOwner = c("InstanceOwner", {id("InstId", child)});
        currentScope = instanceScopes.at(child);
        evaluationScope = &native.body;
        auto value = expr(*e);
        instanceSymbols[child] = symbolIds;
        instanceTypes[child] = typeIds;
        instanceFields[child] = fieldIds;
        binding = c("InputDefault", {value});
        symbolIds = std::move(parentSymbols);
        typeIds = std::move(parentTypes);
        fieldIds = std::move(parentFields);
        currentInstance = parentInstance;
        currentOwner = std::move(parentOwner);
        currentScope = parentScope;
        evaluationScope = parentEval;
      } else
        binding = c("InputValue", {expr(*e)});
    } else {
      if (e->kind == ExpressionKind::Assignment) {
        auto &a = e->as<AssignmentExpression>();
        binding = c("OutputValue",
                    {target(a.left()),
                     buildOutputContext(*this, a.right(), port.getType(), child).first});
      } else {
        auto childTy = id("TyId", instanceTypes.at(child).at(&port.getType()));
        binding = c("OutputValue", {target(*e), c("ChildResult", {childTy})});
      }
    }
    auto an = node(range);
    assocs.push_back(c("Build_PortAssociation", {pid, c(form), binding, an}));
    ++ordinal;
  }
  inst.args[7] = list(assocs);
}
void Mapper::generated(const GenerateBlockSymbol &g) {
  if (g.isUninstantiated) {
    return;
  }
  auto savedScope = currentScope;
  auto savedEval = evaluationScope;
  auto n = scopes.size();
  currentScope = n;
  evaluationScope = &g;
  auto org = symbolOrigin(g);
  Term index = none();
  if (g.arrayIndex) {
    auto v = g.arrayIndex->as<int64_t>();
    if (!v)
      throw std::runtime_error("generate index limit");
    index = some(z(*v));
  }
  std::string external = g.getExternalName();
  if (g.arrayIndex &&
      g.getParentScope()->asSymbol().kind == SymbolKind::GenerateBlockArray) {
    auto &array = g.getParentScope()->asSymbol().as<GenerateBlockArraySymbol>();
    external = array.getExternalName() + "[" +
               std::to_string(*g.arrayIndex->as<int64_t>()) + "]";
  }
  auto occurrence = c("Build_GenerateOccurrence",
                      {num(g.constructIndex), index, str(external)});
  scopes.push_back(pair(
      id("ScId", n),
      c("Build_Scope", {c("GenerateScope"),
                        c("InstanceOwner", {id("InstId", currentInstance)}),
                        some(id("ScId", savedScope)), some(str(external)),
                        list(), some(occurrence), org})));
  generatedIds.push_back(id("ScId", n));
  members(g);
  currentScope = savedScope;
  evaluationScope = savedEval;
}
} // namespace cyclith
