#pragma once
#include "slang/ast/statements/ConditionalStatements.h"
#include "slang/numeric/SVInt.h"
#include "slang/text/SourceLocation.h"
#include "term.hpp"
#include <map>
#include <set>

namespace slang {
class SourceManager;
} // namespace slang
namespace slang::ast {
class ConversionExpression;
class VariableSymbol;
class GenerateBlockSymbol;
class SubroutineSymbol;
} // namespace slang::ast
namespace cyclith {
using namespace slang;
using namespace slang::ast;
SourceLocation resolveToSource(const SourceManager &sm, SourceLocation loc);
void rejectSlangV91DescendingIndexedPattern(const Expression *e);
struct Mapper {
  // Elaboration owners must outlive this session; IDs allocate in traversal order.

  Mapper(Compilation &c, const InstanceSymbol &t);
  Term run();
  void collectDiagnostics();

  // A session owns serialized tables, never borrowed nodes beyond elaboration
  // lifetime.
  Compilation &compilation;
  const InstanceSymbol &top;
  std::map<BufferID, std::pair<size_t, size_t>> files;
  size_t currentInstance = 0, currentScope = 0;
  bool occurrenceContext = false;
  Term currentOwner = c("InstanceOwner", {id("InstId", 0)});
  std::map<const Symbol *, size_t> fieldIds, functionIds, packageIds;
  std::map<const Symbol *, size_t> sharedSymbols, sharedFields;
  std::map<const Scope *, std::pair<Term, size_t>> globalContexts;
  std::vector<Term> fieldsTable, functions, packages;
  void globals();
  Term importDeclaration(const Symbol &);
  size_t function(const SubroutineSymbol &);
  Term aggregate(const Expression &, Term);
  void enumValue(const Symbol &);

  const Scope *evaluationScope = nullptr;
  std::vector<Term> instances;
  std::map<const Symbol *, Term> definitionIds;
  std::vector<std::map<const Symbol *, size_t>> instanceSymbols;
  std::vector<std::map<const Type *, size_t>> instanceTypes;
  std::vector<std::map<const Symbol *, size_t>> instanceFields;
  std::vector<size_t> instanceScopes;
  std::vector<Term> configValues, childIds, generatedIds;
  size_t instance(const InstanceSymbol &, Term parent);
  void members(const Scope &);
  void allocate(const Symbol &);
  void generated(const GenerateBlockSymbol &);
  void connections(const InstanceSymbol &, size_t child);
  Term outputContext(const Expression &, const Type &childType);

  std::map<const Type *, size_t> typeIds, sharedTypes;
  std::map<const Symbol *, size_t> symbolIds;
  struct Diagnostic { std::string code, severity, message; };
  std::vector<Diagnostic> diagnostics;
  std::vector<Term> types, symbols, definitions, ports, items, scopes, processes;
  uint64_t occurrence = 0, sourceOccurrence = 0, nodes = 0;
  const uint64_t maxNodes = 20000, maxWidth = 4096;

  void budget();
  Term anchor(SourceRange range);
  SourceRange symbolRange(const Symbol &s);
  Term origin(SourceRange range, bool written,
              std::string role = "ImplicitInserted");
  Term symbolOrigin(const Symbol &s);
  Term annotation(const Expression &e);
  Term packed(const Type &t);
  Term newDefinition(std::string name, std::string kind, Term org);
  Term type(const Type &t, unsigned depth = 0);
  SVInt staticInteger(const Expression &e);
  Term bits(const SVInt &v);
  Term staticValue(const ConstantValue &, unsigned depth = 0);
  uint64_t count(const Expression &e);
  Term constant(const Expression &e, const SVInt &v, Term ann);
  Term seq(const std::vector<Term> &xs);
  Term expr(const Expression &e, unsigned depth = 0);
  Term query(const Expression &, Term);
  Term node(SourceRange r);
  Term loopStatement(const Statement &, Term, size_t, unsigned);
  Term caseStatement(const Statement &statement, Term an, size_t scope,
                     unsigned depth);
  Term qualifier(UniquePriorityCheck q);
  Term target(const Expression &e, unsigned depth = 0);
  Term conversion(const ConversionExpression &v);
  Term captured(const Expression &e, unsigned depth = 0);
  Term compound(const Expression &e, unsigned depth = 0);
  void local(const VariableSymbol &v, size_t scope);
  Term stmtseq(const Statement &s, size_t scope, unsigned depth);
  Term stmt(const Statement &s, size_t scope = 0, unsigned depth = 0);
  void declarationInit(const VariableSymbol &v);
  void events(const TimingControl &t, std::vector<Term> &out,
              unsigned depth = 0);
  bool isStaticNoOpInitial(const Statement &s, unsigned depth = 0);
  void process(const ProceduralBlockSymbol &p);
};
} // namespace cyclith
