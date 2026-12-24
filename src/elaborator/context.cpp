#include "mapper.hpp"
#include "slang/ast/Compilation.h"
#include "slang/ast/symbols/InstanceSymbols.h"
#include "slang/diagnostics/DiagnosticEngine.h"
#include "slang/syntax/AllSyntax.h"
#include "slang/text/SourceManager.h"
#include <algorithm>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
namespace cyclith {
Mapper::Mapper(Compilation &c, const InstanceSymbol &t)
    : compilation(c), top(t), evaluationScope(&t.body) {}

void Mapper::budget() {
  if (++nodes > maxNodes)
    throw std::runtime_error("resource: constructor/node limit");
}

static SourceLocation resolveToSource(const SourceManager &sm,
                                      SourceLocation loc) {
  while (loc.valid()) {
    loc = sm.getFullyExpandedLoc(loc);
    auto inc = sm.getIncludedFrom(loc.buffer());
    if (!inc.valid())
      break;
    loc = inc;
  }
  return loc;
}

Term Mapper::anchor(SourceRange range) {
  // Macro replacement buffers (including command-line predefines) and
  // included headers are not top-level source buffers. Anchor expanded syntax
  // at the invocation/include site in the snapshotted source file.
  auto &sm = *compilation.getSourceManager();
  range = {resolveToSource(sm, range.start()),
           resolveToSource(sm, range.end())};
  if (!range.start().valid() || !range.end().valid() ||
      range.start().buffer() != range.end().buffer())
    throw std::runtime_error("provenance: missing or foreign range");
  auto file = files.find(range.start().buffer());
  if (file == files.end())
    throw std::runtime_error("provenance: unknown buffer");
  auto a = range.start().offset(), b = range.end().offset();
  if (a > b || b > file->second.second)
    throw std::runtime_error("provenance: range bounds");
  return c("Build_SourceAnchor",
           {id("SrcOccId", sourceOccurrence++),
            c("Build_SourceSpan",
              {id("FlId", file->second.first), num(a), num(b)})});
}

SourceRange Mapper::symbolRange(const Symbol &s) {
  if (auto *syntax = s.getSyntax())
    return syntax->sourceRange();
  auto location = resolveToSource(*compilation.getSourceManager(), s.location);
  if (!location.valid() || !files.count(location.buffer()) ||
      location.offset() >= files.at(location.buffer()).second)
    throw std::runtime_error("provenance: declaration location");
  // Related identifier anchor, explicitly derived, not a fictitious whole
  // declaration.
  auto length = location == s.location ? std::max<size_t>(1, s.name.size()) : 1;
  if (location.offset() + length > files.at(location.buffer()).second)
    throw std::runtime_error("provenance: identifier bounds");
  return {location, location + length};
}

Term Mapper::origin(SourceRange range, bool written, std::string role) {
  auto a = anchor(range);
  auto occurrence =
      occurrenceContext ? some(id("InstId", currentInstance)) : none();
  if (written)
    return c("WrittenOrigin", {a, occurrence});
  return c("AnchoredDerivedOrigin", {c(role), ne(a), occurrence});
}

Term Mapper::symbolOrigin(const Symbol &s) {
  return origin(symbolRange(s), s.getSyntax() != nullptr);
}

Term Mapper::annotation(const Expression &e) {
  budget();
  return c("Build_ExprAnn",
           {c("Build_NodeAnn", {id("OccId", occurrence++),
                                origin(e.sourceRange, e.syntax != nullptr)}),
            type(*e.type)});
}

Term Mapper::newDefinition(std::string name, std::string kind, Term org) {
  auto n = definitions.size();
  Term sid = none();
  if (org.tag == "WrittenOrigin")
    sid = some(org.args[0].args[0]);
  else if (org.tag == "AnchoredDerivedOrigin")
    sid = some(org.args[1].args[0].args[0]);
  definitions.push_back(
      pair(id("DefId", n),
           c("Build_DefinitionEntry", {c(kind), str(name), sid, org})));
  return id("DefId", n);
}

Term Mapper::node(SourceRange r) {
  budget();
  return c("Build_NodeAnn", {id("OccId", occurrence++), origin(r, true)});
}
void Mapper::collectDiagnostics() {
  // Archive diagnostics after lazy binding; errors never become successful
  // data.
  auto ds = compilation.getAllDiagnostics();
  DiagnosticEngine engine(*compilation.getSourceManager());
  for (auto &d : ds) {
    auto severity = engine.getSeverity(d.code, d.location);
    if (severity == DiagnosticSeverity::Error || severity == DiagnosticSeverity::Fatal)
      throw std::runtime_error(
          "elaborator: " +
          DiagnosticEngine::reportAll(*compilation.getSourceManager(), ds));
    if (severity == DiagnosticSeverity::Ignored)
      throw std::runtime_error("unexpected ignored diagnostic");
    std::ostringstream code;
    code << d.code;
    diagnostics.push_back({code.str(),
        severity == DiagnosticSeverity::Note ? "note" : "warning",
        engine.formatMessage(d)});
  }
}
} // namespace cyclith
