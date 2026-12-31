#include "mapper.hpp"
#include "source_review.hpp"
#include "slang/parsing/Preprocessor.h"
#include "generated/schema_table.hpp"
#include "slang/ast/Compilation.h"
#include "slang/ast/symbols/BlockSymbols.h"
#include "slang/ast/symbols/CompilationUnitSymbols.h"
#include "slang/ast/symbols/InstanceSymbols.h"
#include "slang/ast/symbols/ParameterSymbols.h"
#include "slang/diagnostics/DiagnosticEngine.h"
#include "slang/syntax/SyntaxTree.h"
#include "slang/text/Json.h"
#include "slang/text/SourceManager.h"
#include <algorithm>
#include <fstream>
#include <functional>
#include <iostream>
#include <sstream>
#include <stdexcept>
using namespace cyclith;
int main(int argc, char **argv) {
  try {
    if (argc < 4)
      throw std::runtime_error("usage: slang-elaborator TOP DATA [--unit "
                               "FILE...] [--incdir DIR] [--param NAME=VALUE] [--define NAME[=VALUE]]");
    CompilationOptions opts;
    parsing::PreprocessorOptions ppOpts;
    opts.topModules.emplace(argv[1]);
    struct Input {
      std::string text;
      size_t unit;
    };
    std::vector<Input> inputs;
    std::vector<std::string> incDirs;
    size_t unit = 0;
    for (int n = 3; n < argc; ++n) {
      std::string arg = argv[n];
      if (arg == "--unit") {
        ++unit;
        continue;
      }
      if (arg == "--incdir") {
        if (++n == argc)
          throw std::runtime_error("include directory missing");
        incDirs.push_back(argv[n]);
        continue;
      }
      if (arg == "--param") {
        if (++n == argc)
          throw std::runtime_error("parameter value missing");
        opts.paramOverrides.push_back(argv[n]);
        continue;
      }
      if (arg == "--define") {
        if (++n == argc)
          throw std::runtime_error("macro definition missing");
        ppOpts.predefines.push_back(argv[n]);
        continue;
      }
      std::ifstream file(arg, std::ios::binary);
      if (!file)
        throw std::runtime_error("source I/O");
      std::string text((std::istreambuf_iterator<char>(file)), {});
      if (text.size() > 1024 * 1024)
        throw std::runtime_error("resource: file size");
      inputs.push_back({text, unit});
    }
    if (inputs.empty())
      throw std::runtime_error("no files");
    SourceManager sourceManager;
    const bool allowIncludes = !incDirs.empty();
    for (const auto &dir : incDirs) {
      if (sourceManager.addUserDirectories(dir))
        throw std::runtime_error("include directory I/O");
    }
    for (const auto& definition : ppOpts.predefines) {
      if (definition.find_first_of("`\r\n") != std::string::npos ||
          definition.find('\0') != std::string::npos ||
          definition.find("/*") != std::string::npos ||
          definition.find("//") != std::string::npos)
        throw std::runtime_error("unsafe macro predefine");
    }
    Compilation compilation{Bag(opts)};
    std::set<BufferID> reviewedBuffers;
    auto addTree = [&](const std::vector<SourceBuffer>& unitBuffers) {
      auto tree = syntax::SyntaxTree::fromBuffers(unitBuffers, sourceManager, Bag(ppOpts));
      for (const auto &inc : tree->getIncludeDirectives()) {
        if (inc.isSystem)
          throw std::runtime_error("unadmitted system include");
        if (inc.buffer.id && reviewedBuffers.insert(inc.buffer.id).second)
          reviewDirectives(inc.buffer, sourceManager, true);
      }
      compilation.addSyntaxTree(tree);
    };
    std::vector<SourceBuffer> buffers, allBuffers;
    size_t last = inputs.front().unit;
    for (size_t i = 0; i < inputs.size(); ++i) {
      auto &in = inputs[i];
      if (in.unit != last) {
        addTree(buffers);
        buffers.clear();
        last = in.unit;
      }
      auto buffer =
          sourceManager.assignText("source" + std::to_string(i), in.text);
      reviewDirectives(buffer, sourceManager, allowIncludes);
      reviewedBuffers.insert(buffer.id);
      buffers.push_back(buffer);
      allBuffers.push_back(buffer);
    }
    addTree(buffers);
    auto &root = compilation.getRoot();
    if (root.topInstances.size() != 1)
      throw std::runtime_error("top count");
    std::set<const syntax::SyntaxNode*> reachableModules;
    std::set<const Scope*> visitedScopes;
    std::function<void(const Scope&)> collectReachable = [&](const Scope &scope) {
      if (!visitedScopes.insert(&scope).second)
        return;
      for (auto &member : scope.members()) {
        if (member.kind == SymbolKind::Instance) {
          auto &inst = member.as<InstanceSymbol>();
          if (auto *syn = inst.body.getDefinition().getSyntax())
            reachableModules.insert(syn);
          if (auto *syn = inst.body.getSyntax())
            reachableModules.insert(syn);
          collectReachable(inst.body);
        } else if (member.kind == SymbolKind::GenerateBlock) {
          auto &gb = member.as<GenerateBlockSymbol>();
          if (!gb.isUninstantiated)
            collectReachable(gb);
        } else if (member.kind == SymbolKind::GenerateBlockArray) {
          for (auto *entry : member.as<GenerateBlockArraySymbol>().entries) {
            if (entry && !entry->isUninstantiated)
              collectReachable(*entry);
          }
        }
      }
    };
    {
      auto &topInst = *root.topInstances[0];
      if (auto *syn = topInst.body.getDefinition().getSyntax())
        reachableModules.insert(syn);
      if (auto *syn = topInst.body.getSyntax())
        reachableModules.insert(syn);
      collectReachable(topInst.body);
    }
    for (auto &tree : compilation.getSyntaxTrees()) {
      SourceReview review;
      review.reachableModules = &reachableModules;
      tree->root().visit(review);
    }
    DiagnosticEngine diagnosticEngine(sourceManager);
    for (auto &d : compilation.getAllDiagnostics())
      if (diagnosticEngine.getSeverity(d.code, d.location) == DiagnosticSeverity::Error ||
          diagnosticEngine.getSeverity(d.code, d.location) == DiagnosticSeverity::Fatal)
        throw std::runtime_error(
            "elaborator: " +
            DiagnosticEngine::reportAll(*compilation.getSourceManager(),
                                        compilation.getAllDiagnostics()));
    Mapper mapper(compilation, *root.topInstances[0]);
    for (size_t i = 0; i < allBuffers.size(); ++i)
      mapper.files[allBuffers[i].id] = {i, inputs[i].text.size()};
    for (auto &param : opts.paramOverrides) {
      auto at = param.find('=');
      if (at == std::string::npos || at == 0 || at + 1 == param.size())
        throw std::runtime_error("invalid top parameter override");
      auto name = param.substr(0, at);
      bool found = false;
      for (auto *p : root.topInstances[0]->body.getParameters())
        if (p->symbol.name == name) {
          if (p->isLocalParam())
            throw std::runtime_error("top localparam override");
          found = true;
        }
      if (!found)
        throw std::runtime_error("unknown top parameter");
    }
    auto core = mapper.run();
    mapper.collectDiagnostics();
    cyclith::JsonWriter j;
    j.startObject();
    j.writeProperty("format");
    j.writeValue(std::string_view("cyclith-ir-1"));
    j.writeProperty("syntax_sha256");
    j.writeValue(std::string_view(syntax_sha256));
    j.writeProperty("design");
    write_readable(j, core, "TypedDesign");
    j.writeProperty("diagnostics");
    j.startArray();
    for (auto &d : mapper.diagnostics) {
      j.startObject();
      j.writeProperty("code"); j.writeValue(std::string_view(d.code));
      j.writeProperty("severity"); j.writeValue(std::string_view(d.severity));
      j.writeProperty("message"); j.writeValue(std::string_view(d.message));
      j.endObject();
    }
    j.endArray();
    j.endObject();
    std::ofstream out(argv[2], std::ios::binary);
    out << j.view() << '\n';
    if (!out)
      throw std::runtime_error("output I/O");
    return 0;
  } catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
  }
}
