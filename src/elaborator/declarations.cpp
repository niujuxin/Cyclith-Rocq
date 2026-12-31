#include "mapper.hpp"
#include "slang/ast/Compilation.h"
#include "slang/ast/expressions/AssignmentExpressions.h"
#include "slang/ast/symbols/BlockSymbols.h"
#include "slang/ast/symbols/CompilationUnitSymbols.h"
#include "slang/ast/symbols/InstanceSymbols.h"
#include "slang/ast/symbols/MemberSymbols.h"
#include "slang/ast/symbols/ParameterSymbols.h"
#include "slang/ast/symbols/PortSymbols.h"
#include "slang/ast/symbols/SubroutineSymbols.h"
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
void Mapper::allocate(const Symbol &s) {
  if (symbolIds.count(&s))
    return;
  if (s.kind == SymbolKind::WildcardImport ||
      s.kind == SymbolKind::ExplicitImport) {
    importDeclaration(s);
    return;
  }
  if (s.kind == SymbolKind::TransparentMember) {
    auto &wrapped = s.as<TransparentMemberSymbol>().wrapped;
    enumValue(wrapped);
    symbolIds[&s] = symbolIds.at(&wrapped);
    return;
  }
  if (s.kind == SymbolKind::EnumValue) {
    enumValue(s);
    return;
  }
  if (s.kind == SymbolKind::Subroutine) {
    function(s.as<SubroutineSymbol>());
    return;
  }
  if (s.kind == SymbolKind::Parameter) {
    auto &p = s.as<ParameterSymbol>();
    rejectSlangV91DescendingIndexedPattern(p.getInitializer());
    auto &v = p.getValue();
    auto n = symbols.size();
    symbolIds[&s] = n;
    auto org = symbolOrigin(s);
    auto def =
        newDefinition(std::string(s.name), "ValueDeclarationDefinition", org);
    definitionIds[&s] = def;
    auto ty = type(p.getType());
    auto value = c("Build_TypedConstant", {ty, staticValue(v)});
    symbols.push_back(pair(
        id("SymId", n),
        c("Build_Symbol", {str(s.name), ty, id("ScId", currentScope),
                           currentOwner, def, c("ParameterSymbol"), c("NoNet"),
                           c("StaticLifetime"), some(value), org})));
    if (currentOwner.tag == "InstanceOwner")
      configValues.push_back(c("ConcreteParameter", {id("SymId", n), value}));
  } else if (s.kind == SymbolKind::Net || s.kind == SymbolKind::Variable) {
    auto &v = s.as<ValueSymbol>();
    if (s.kind == SymbolKind::Net) {
      auto &net = s.as<NetSymbol>();
      auto strength = net.getDriveStrength();
      if (net.isImplicit)
        throw std::runtime_error("implicit net rejected");
      if (net.netType.netKind != NetType::Wire || net.getDelay() ||
          net.getChargeStrength() || strength.first || strength.second)
        throw std::runtime_error("unsupported net kind/delay/strength");
    }
    auto n = symbols.size();
    symbolIds[&s] = n;
    auto org = symbolOrigin(s);
    auto def =
        newDefinition(std::string(s.name), "ValueDeclarationDefinition", org);
    symbols.push_back(pair(
        id("SymId", n),
        c("Build_Symbol",
          {str(s.name), type(v.getType()), id("ScId", currentScope),
           currentOwner, def,
           c(s.kind == SymbolKind::Net ? "InternalNet" : "MutableVariable"),
           c(s.kind == SymbolKind::Net ? "WireNet" : "NoNet"),
           c("StaticLifetime"), none(), org})));
  } else if (s.kind != SymbolKind::Port &&
             s.kind != SymbolKind::ContinuousAssign &&
             s.kind != SymbolKind::TypeAlias &&
             s.kind != SymbolKind::ProceduralBlock &&
             s.kind != SymbolKind::StatementBlock &&
             s.kind != SymbolKind::Instance &&
             s.kind != SymbolKind::GenerateBlock &&
             s.kind != SymbolKind::GenerateBlockArray &&
             s.kind != SymbolKind::Genvar &&
             s.kind != SymbolKind::WildcardImport &&
             s.kind != SymbolKind::ExplicitImport)
    throw std::runtime_error("unsupported module member: " +
                             std::string(toString(s.kind)));
  if (symbolIds.count(&s))
    scopes[currentScope].args[1].args[4].args.push_back(
        id("SymId", symbolIds.at(&s)));
  if (s.kind == SymbolKind::TypeAlias)
    type(s.as<Type>());
}
} // namespace cyclith
