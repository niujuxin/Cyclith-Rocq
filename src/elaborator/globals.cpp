#include "mapper.hpp"
#include "slang/ast/Compilation.h"
#include "slang/ast/symbols/CompilationUnitSymbols.h"
#include "slang/ast/symbols/MemberSymbols.h"
#include "slang/ast/symbols/ParameterSymbols.h"
#include "slang/ast/symbols/SubroutineSymbols.h"
#include "slang/ast/types/AllTypes.h"
#include "slang/text/SourceManager.h"
#include <algorithm>
#include <stdexcept>
namespace cyclith {
void Mapper::enumValue(const Symbol &s) {
  if (symbolIds.count(&s))
    return;
  auto &v = s.as<EnumValueSymbol>();
  rejectSlangV91DescendingIndexedPattern(v.getInitializer());
  auto n = symbols.size();
  symbolIds[&s] = n;
  symbols.push_back(c("pending"));
  auto ty = type(v.getType());
  auto org = symbolOrigin(s);
  auto value = c("Build_TypedConstant", {ty, staticValue(v.getValue())});
  auto def =
      newDefinition(std::string(s.name), "ValueDeclarationDefinition", org);
  definitionIds[&s] = def;
  symbols[n] = pair(
      id("SymId", n),
      c("Build_Symbol", {str(s.name), ty, id("ScId", currentScope),
                         currentOwner, def, c("ConstantSymbol"), c("NoNet"),
                         c("StaticLifetime"), some(value), org}));
  scopes[currentScope].args[1].args[4].args.push_back(id("SymId", n));
}
void Mapper::globals() {
  auto &sm = *compilation.getSourceManager();
  auto ps = compilation.getPackages();
  ps.erase(std::remove_if(ps.begin(), ps.end(),
                          [&](auto *p) {
                            auto loc = resolveToSource(sm, p->location);
                            return !loc.valid() || !files.count(loc.buffer());
                          }),
           ps.end());
  auto packageOrderKey = [&](const PackageSymbol *p) {
    std::vector<SourceLocation> chain;
    auto loc = p->location;
    while (loc.valid()) {
      loc = sm.getFullyExpandedLoc(loc);
      chain.push_back(loc);
      auto inc = sm.getIncludedFrom(loc.buffer());
      if (!inc.valid())
        break;
      loc = inc;
    }
    std::reverse(chain.begin(), chain.end());
    std::vector<uint64_t> key;
    if (!chain.empty()) {
      key.push_back(files.at(chain.front().buffer()).first);
      for (auto l : chain)
        key.push_back(l.offset());
    }
    key.push_back(p->location.offset());
    return key;
  };
  std::sort(ps.begin(), ps.end(), [&](auto *a, auto *b) {
    auto ka = packageOrderKey(a), kb = packageOrderKey(b);
    return ka != kb ? ka < kb : a->name < b->name;
  });
  for (auto *p : ps) {
    auto n = packages.size();
    packageIds[p] = n;
    packages.push_back(c("pending"));
  }
  struct Context {
    const Scope *scope;
    Term owner;
    size_t scopeId;
    const PackageSymbol *package;
  };
  std::vector<Context> contexts;
  size_t unit = 0;
  for (auto *u : compilation.getRoot().compilationUnits) {
    auto owner = c("UnitOwner", {num(unit++)});
    auto sc = scopes.size();
    Term org = c("NoSourceOrigin",
                 {c("BuiltinTypeOrigin", {str("compilation-unit")})});
    scopes.push_back(
        pair(id("ScId", sc), c("Build_Scope", {c("UnitScope"), owner, none(),
                                               none(), list(), none(), org})));
    contexts.push_back({u, owner, sc, nullptr});
  }
  for (auto *p : ps) {
    auto sc = scopes.size();
    auto owner = c("PackageOwner", {id("PkgId", packageIds.at(p))});
    auto org = symbolOrigin(*p);
    scopes.push_back(
        pair(id("ScId", sc),
             c("Build_Scope", {c("PackageScope"), owner, none(),
                               some(str(p->name)), list(), none(), org})));
    contexts.push_back({p, owner, sc, p});
  }
  for (auto &ctx : contexts)
    globalContexts[ctx.scope] = {ctx.owner, ctx.scopeId};
  auto enter = [&](const Context &ctx) {
    currentOwner = ctx.owner;
    currentScope = ctx.scopeId;
    evaluationScope = ctx.scope;
  };
  for (auto &ctx : contexts) {
    enter(ctx);
    for (auto &s : ctx.scope->members())
      if (s.kind == SymbolKind::Parameter || s.kind == SymbolKind::TypeAlias ||
          s.kind == SymbolKind::EnumValue ||
          s.kind == SymbolKind::TransparentMember)
        allocate(s);
  }
  sharedSymbols = symbolIds;
  for (auto &ctx : contexts) {
    enter(ctx);
    for (auto &s : ctx.scope->members()) {
      if (s.kind == SymbolKind::Subroutine)
        function(s.as<SubroutineSymbol>());
      else if (s.kind == SymbolKind::WildcardImport ||
               s.kind == SymbolKind::ExplicitImport)
        importDeclaration(s);
      else if (s.kind != SymbolKind::Parameter &&
               s.kind != SymbolKind::TypeAlias &&
               s.kind != SymbolKind::EnumValue &&
               s.kind != SymbolKind::TransparentMember &&
               s.kind != SymbolKind::Package &&
               s.kind != SymbolKind::Definition)
        throw std::runtime_error("unsupported global member: " +
                                 std::string(toString(s.kind)));
    }
  }
  for (auto &ctx : contexts)
    if (ctx.package) {
      enter(ctx);
      auto *p = ctx.package;
      auto n = packageIds.at(p);
      auto org = symbolOrigin(*p);
      auto def = newDefinition(std::string(p->name), "PackageDefinition", org);
      std::vector<Term> ts, fs, imports;
      for (auto &s : p->members()) {
        if (s.kind == SymbolKind::TypeAlias)
          ts.push_back(type(s.as<Type>()));
        if (s.kind == SymbolKind::Subroutine)
          fs.push_back(id("FnId", functionIds.at(&s)));
        if (s.kind == SymbolKind::WildcardImport ||
            s.kind == SymbolKind::ExplicitImport)
          imports.push_back(importDeclaration(s));
      }
      packages[n] =
          pair(id("PkgId", n),
               c("Build_Package", {def, id("ScId", ctx.scopeId),
                                   scopes[ctx.scopeId].args[1].args[4],
                                   list(ts), list(fs), list(imports)}));
    }
  sharedSymbols = symbolIds;
  sharedTypes = typeIds;
  sharedFields = fieldIds;
}
Term Mapper::importDeclaration(const Symbol &s) {
  const PackageSymbol *p = nullptr;
  const Symbol *member = nullptr;
  bool wildcard = s.kind == SymbolKind::WildcardImport;
  if (wildcard)
    p = s.as<WildcardImportSymbol>().getPackage();
  else {
    auto &i = s.as<ExplicitImportSymbol>();
    p = i.package();
    member = i.importedSymbol();
  }
  if (!p || !packageIds.count(p))
    throw std::runtime_error("unresolved import package");
  std::vector<Term> names;
  if (member) {
    if (!definitionIds.count(member))
      definitionIds[member] = newDefinition(
          std::string(member->name),
          member->kind == SymbolKind::Subroutine ? "FunctionDefinition"
          : member->kind == SymbolKind::TypeAlias
              ? "TypeDefinition"
              : "ValueDeclarationDefinition",
          symbolOrigin(*member));
    names.push_back(definitionIds.at(member));
  }
  auto result = c("Build_PackageImport",
                  {id("PkgId", packageIds.at(p)), boolean(wildcard),
                   list(names), symbolOrigin(s)});
  return result;
}
} // namespace cyclith
