#include "mapper.hpp"
#include "slang/ast/Compilation.h"
#include "slang/ast/expressions/AssignmentExpressions.h"
#include "slang/ast/symbols/BlockSymbols.h"
#include "slang/ast/symbols/CompilationUnitSymbols.h"
#include "slang/ast/symbols/InstanceSymbols.h"
#include "slang/ast/symbols/MemberSymbols.h"
#include "slang/ast/symbols/ParameterSymbols.h"
#include "slang/ast/symbols/PortSymbols.h"
#include "slang/ast/symbols/VariableSymbols.h"
#include "slang/ast/types/AllTypes.h"
#include "slang/ast/types/NetType.h"
#include "slang/syntax/AllSyntax.h"
#include "slang/text/SourceManager.h"
#include <algorithm>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
namespace cyclith {
void Mapper::members(const Scope &scope) {
  for (auto &s : scope.members())
    if (s.kind != SymbolKind::WildcardImport &&
        s.kind != SymbolKind::ExplicitImport &&
        s.kind != SymbolKind::Subroutine)
      allocate(s);
  for (auto &s : scope.members())
    if (s.kind == SymbolKind::Subroutine)
      allocate(s);
  for (auto &s : scope.members())
    if (s.kind == SymbolKind::ProceduralBlock)
      process(s.as<ProceduralBlockSymbol>());
    else if (s.kind == SymbolKind::Net) {
      auto &v = s.as<NetSymbol>();
      if (auto *init = v.getInitializer()) {
        auto sid = symbolIds.at(&s);
        auto ann =
            c("Build_ExprAnn", {node(symbolRange(s)), type(v.getType())});
        auto lhs = c("LSymbol", {ann, id("SymId", sid)});
        auto rhs = expr(*init);
        items.push_back(
            c("ContinuousItem",
              {c("Build_Continuous", {lhs, rhs, node(symbolRange(s))})}));
      }
    } else if (s.kind == SymbolKind::Variable) {
      declarationInit(s.as<VariableSymbol>());
    } else if (s.kind == SymbolKind::Instance) {
      auto savedInstance = currentInstance;
      auto savedScope = currentScope;
      auto child =
          instance(s.as<InstanceSymbol>(), some(id("InstId", currentInstance)));
      currentInstance = savedInstance;
      currentScope = savedScope;
      childIds.push_back(id("InstId", child));
      connections(s.as<InstanceSymbol>(), child);
    } else if (s.kind == SymbolKind::GenerateBlock)
      generated(s.as<GenerateBlockSymbol>());
    else if (s.kind == SymbolKind::GenerateBlockArray) {
      auto &a = s.as<GenerateBlockArraySymbol>();
      if (!a.valid)
        throw std::runtime_error("invalid generate array");
      for (auto *e : a.entries)
        generated(*e);
    } else if (s.kind == SymbolKind::ContinuousAssign) {
      auto &v = s.as<ContinuousAssignSymbol>();
      auto strengths = v.getDriveStrength();
      if (v.getDelay() || strengths.first || strengths.second)
        throw std::runtime_error("timed/strength continuous assignment");
      auto &a = v.getAssignment().as<AssignmentExpression>();
      if (a.isNonBlocking() || a.op || a.timingControl)
        throw std::runtime_error("unsupported assignment target");
      auto lhs = target(a.left());
      auto rhs = expr(a.right());
      items.push_back(c(
          "ContinuousItem",
          {c("Build_Continuous", {lhs, rhs,
                                  c("Build_NodeAnn", {id("OccId", occurrence++),
                                                      symbolOrigin(s)})})}));
    }
}
size_t Mapper::instance(const InstanceSymbol &native, Term parent) {
  if (instances.size() > 1024)
    throw std::runtime_error("instance resource limit");
  auto savedOccurrence = occurrenceContext;
  occurrenceContext = true;
  auto savedOwner = currentOwner;
  auto savedSymbols = symbolIds;
  auto savedTypes = typeIds;
  auto savedFields = fieldIds;
  auto savedItems = std::move(items), savedConfig = std::move(configValues),
       savedChildren = std::move(childIds),
       savedGenerated = std::move(generatedIds);
  auto savedEval = evaluationScope;
  auto savedInstance = currentInstance, savedScope = currentScope;
  currentInstance = instances.size();
  auto number = currentInstance;
  instances.push_back(c("pending"));
  instanceSymbols.emplace_back();
  instanceTypes.emplace_back();
  instanceFields.emplace_back();
  instanceScopes.push_back(0);
  currentScope = scopes.size();
  auto scopeNumber = currentScope;
  evaluationScope = &native.body;
  // Never substitute getCanonicalBody(): each configured occurrence owns fresh
  // storage.
  symbolIds = sharedSymbols;
  currentOwner = c("InstanceOwner", {id("InstId", currentInstance)});
  typeIds = sharedTypes;
  fieldIds = sharedFields;
  items.clear();
  configValues.clear();
  childIds.clear();
  generatedIds.clear();
  auto org = symbolOrigin(native);
  auto &def = native.getDefinition();
  Term moduleDef;
  if (definitionIds.count(&def))
    moduleDef = definitionIds.at(&def);
  else {
    moduleDef = newDefinition(std::string(def.name), "ModuleDefinition",
                              symbolOrigin(def));
    definitionIds[&def] = moduleDef;
  }
  scopes.push_back(pair(
      id("ScId", currentScope),
      c("Build_Scope",
        {c("ModuleScope"), c("InstanceOwner", {id("InstId", currentInstance)}),
         none(), some(str(native.name)), list(), none(), org})));
  for (auto &s : native.body.members())
    if (s.kind != SymbolKind::Subroutine)
      allocate(s);
  for (auto &s : native.body.members())
    if (s.kind == SymbolKind::Subroutine)
      allocate(s);
  std::vector<Term> portIds;
  for (auto *p : native.body.getPortList()) {
    if (p->kind != SymbolKind::Port)
      throw std::runtime_error("unsupported port kind");
    auto &v = p->as<PortSymbol>();
    if (!v.isAnsiPort || !v.internalSymbol ||
        !symbolIds.count(v.internalSymbol))
      throw std::runtime_error("unsupported internal port");
    if (v.direction != ArgumentDirection::In &&
        v.direction != ArgumentDirection::Out)
      throw std::runtime_error("unsupported direction");
    auto sid = symbolIds.at(v.internalSymbol);
    symbols[sid].args[1].args[5] =
        c(v.direction == ArgumentDirection::In ? "InputStorage"
                                               : "OutputStorage");
    portIds.push_back(id("PtId", ports.size()));
    ports.push_back(pair(
        id("PtId", ports.size()),
        c("Build_PortDecl",
          {id("InstId", currentInstance), str(v.name), type(v.getType()),
           c(v.direction == ArgumentDirection::In ? "PortInput" : "PortOutput"),
           id("SymId", sid), symbolOrigin(v)})));
  }

  members(native.body);
  auto decls = scopes[scopeNumber].args[1].args[4];
  instances[number] =
      pair(id("InstId", number),
           c("Build_InstanceEntry",
             {moduleDef, parent, id("ScId", scopeNumber), org,
              str(native.getHierarchicalPath()), list(configValues),
              list(portIds), list(), decls, list(items), list(childIds),
              list(generatedIds)}));
  instanceSymbols[number] = symbolIds;
  instanceTypes[number] = typeIds;
  instanceFields[number] = fieldIds;
  instanceScopes[number] = scopeNumber;
  occurrenceContext = savedOccurrence;
  currentOwner = savedOwner;
  symbolIds = std::move(savedSymbols);
  typeIds = std::move(savedTypes);
  fieldIds = std::move(savedFields);
  items = std::move(savedItems);
  configValues = std::move(savedConfig);
  childIds = std::move(savedChildren);
  generatedIds = std::move(savedGenerated);
  evaluationScope = savedEval;
  currentInstance = savedInstance;
  currentScope = savedScope;
  return number;
}
Term Mapper::run() {
  globals();
  instance(top, none());
  return c("Build_TypedDesign",
           {list(types), list(fieldsTable), list(symbols), list(scopes),
            list(definitions), list(functions), list(packages), list(processes),
            list(ports), list(instances), ne(id("InstId", 0))});
}
} // namespace cyclith
