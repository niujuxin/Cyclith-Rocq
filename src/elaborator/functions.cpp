#include "mapper.hpp"
#include "slang/ast/symbols/BlockSymbols.h"
#include "slang/ast/symbols/SubroutineSymbols.h"
#include "slang/ast/symbols/VariableSymbols.h"
#include "slang/ast/types/Type.h"
#include <algorithm>
#include <stdexcept>
namespace cyclith {
size_t Mapper::function(const SubroutineSymbol &f) {
  // Publish the ID before traversing the body. The static contract checks cycles.
  if (functionIds.count(&f))
    return functionIds.at(&f);
  if (f.subroutineKind != SubroutineKind::Function || f.flags ||
      !f.returnValVar || f.defaultLifetime != VariableLifetime::Automatic)
    throw std::runtime_error("unsupported function kind/lifetime");
  auto n = functions.size();
  functionIds[&f] = n;
  functions.push_back(c("pending"));
  auto savedOccurrence = occurrenceContext;
  auto savedOwner = currentOwner;
  auto savedScope = currentScope;
  auto savedEval = evaluationScope;
  auto savedSymbols = symbolIds;
  if (globalContexts.count(f.getParentScope())) {
    symbolIds = sharedSymbols;
    occurrenceContext = false;
  }
  currentOwner = c("FunctionOwner", {id("FnId", n)});
  currentScope = scopes.size();
  auto sc = currentScope;
  evaluationScope = &f;
  auto org = symbolOrigin(f);
  auto def = newDefinition(std::string(f.name), "FunctionDefinition", org);
  definitionIds[&f] = def;
  scopes.push_back(
      pair(id("ScId", sc),
           c("Build_Scope", {c("FunctionScope"), currentOwner, none(),
                             some(str(f.name)), list(), none(), org})));
  std::vector<Term> args;
  for (auto *a : f.getArguments()) {
    if (a->direction != ArgumentDirection::In)
      throw std::runtime_error("function output/ref argument");
    local(*a, sc);
    symbols[symbolIds.at(a)].args[1].args[5] = c("FormalInput");
    args.push_back(c("Build_Formal", {id("SymId", symbolIds.at(a))}));
  }
  local(*f.returnValVar, sc);
  auto result = symbolIds.at(f.returnValVar);
  symbols[result].args[1].args[5] = c("FunctionResult");
  for (auto &s : f.members()) {
    if (s.kind == SymbolKind::Variable)
      local(s.as<VariableSymbol>(), sc);
    else if (s.kind == SymbolKind::Parameter ||
             s.kind == SymbolKind::TypeAlias || s.kind == SymbolKind::EnumValue)
      allocate(s);
    else if (s.kind != SymbolKind::FormalArgument &&
             s.kind != SymbolKind::StatementBlock)
      throw std::runtime_error("unsupported function declaration");
  }
  auto body = stmt(f.getBody(), sc);
  std::vector<Term> locals, environment;
  for (size_t sid = 0; sid < symbols.size(); ++sid) {
    auto &symbol = symbols[sid].args[1];
    if (symbol.args[3].tag == "FunctionOwner" &&
        symbol.args[3].args[0].args[0].literal == std::to_string(n))
      locals.push_back(id("SymId", sid));
  }
  // Capture nonlocal reads, not every visible symbol.
  std::set<size_t> dependencies;
  auto collect = [&](auto &&self, const Term &t) -> void {
    if (t.tag == "ERead") {
      auto sid = std::stoull(t.args[1].args[0].literal);
      auto &symbol = symbols[sid].args[1];
      if (symbol.args[3].tag != "FunctionOwner" ||
          symbol.args[3].args[0].args[0].literal != std::to_string(n))
        dependencies.insert(sid);
    }
    for (auto &a : t.args)
      self(self, a);
  };
  collect(collect, body);
  for (auto sid : dependencies)
    environment.push_back(id("SymId", sid));
  functions[n] =
      pair(id("FnId", n), c("Build_Function",
                            {def, id("ScId", sc), list(environment), list(args),
                             type(f.getReturnType()), id("SymId", result),
                             list(locals), body, c("AutomaticLifetime"), org}));
  symbolIds = std::move(savedSymbols);
  occurrenceContext = savedOccurrence;
  currentOwner = savedOwner;
  currentScope = savedScope;
  evaluationScope = savedEval;
  return n;
}
} // namespace cyclith
