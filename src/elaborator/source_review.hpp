#pragma once
#include "slang/syntax/SyntaxVisitor.h"
#include "slang/parsing/Lexer.h"
#include <set>
#include <stdexcept>
#include <string_view>

namespace cyclith {
inline bool isSafeIncludePath(std::string_view path) {
  if (path.empty() || path.front() == '/' || path.front() == '\\' ||
      path.find('\0') != std::string_view::npos)
    return false;
  size_t pos = 0;
  while (pos <= path.size()) {
    auto next = path.find_first_of("/\\", pos);
    auto part = path.substr(pos, next == std::string_view::npos
                                     ? path.size() - pos
                                     : next - pos);
    if (part.empty() || part == "..")
      return false;
    if (next == std::string_view::npos)
      break;
    pos = next + 1;
  }
  return true;
}

// Inspect raw tokens before preprocessing: even disabled branches and macro
// replacement lists cannot hide compiler directives with filesystem effects.
inline void reviewDirectives(slang::SourceBuffer buffer, slang::SourceManager& sm,
                             bool allowIncludes = false) {
  slang::BumpAllocator alloc;
  slang::Diagnostics diagnostics;
  slang::parsing::Lexer lexer(buffer, alloc, diagnostics, sm);
  using T = slang::parsing::TokenKind;
  using K = slang::syntax::SyntaxKind;
  while (true) {
    auto token = lexer.lex();
    if (token.kind == T::EndOfFile)
      break;
    if (token.kind != T::Directive)
      continue;
    switch (token.directiveKind()) {
    case K::DefineDirective: case K::UndefDirective:
    case K::IfDefDirective: case K::IfNDefDirective:
    case K::ElsIfDirective: case K::ElseDirective: case K::EndIfDirective:
    case K::MacroUsage: break;
    case K::DefaultNetTypeDirective: {
      auto arg = lexer.lex();
      if (arg.kind == T::EndOfFile ||
          sm.getLineNumber(arg.location()) != sm.getLineNumber(token.location()) ||
          !(arg.kind == T::WireKeyword ||
            (arg.kind == T::Identifier && arg.rawText() == "none")))
        throw std::runtime_error("unadmitted default_nettype: " +
                                 std::string(arg.rawText()));
      break;
    }
    case K::IncludeDirective: {
      if (!allowIncludes)
        throw std::runtime_error("unadmitted preprocessing directive: " +
                                 std::string(token.rawText()));
      auto arg = lexer.lex();
      auto raw = arg.rawText();
      if (arg.kind != T::StringLiteral ||
          sm.getLineNumber(arg.location()) != sm.getLineNumber(token.location()) ||
          raw.size() < 3 || raw.front() != '"' || raw.back() != '"' ||
          !isSafeIncludePath(raw.substr(1, raw.size() - 2)))
        throw std::runtime_error("unadmitted include target: " +
                                 std::string(raw));
      break;
    }
    default:
      throw std::runtime_error("unadmitted preprocessing directive: " +
                               std::string(token.rawText()));
    }
  }
  if (!diagnostics.empty())
    throw std::runtime_error("source lexical diagnostics");
}

// Syntax, not the elaborated AST: inactive generate branches and uncalled
// functions in --top-reachable modules must receive the same profile review,
// while unreachable sibling modules in multi-module files are skipped.
struct SourceReview : slang::syntax::SyntaxVisitor<SourceReview> {
  const std::set<const slang::syntax::SyntaxNode*>* reachableModules = nullptr;

  void visitToken(slang::parsing::Token token) {
    // Keyword token kinds also cover prototypes / port forms that share node
    // classes with admitted constructs. Strings and escaped identifiers do not
    // have these kinds, even when their spelling resembles a keyword.
    using T = slang::parsing::TokenKind;
    switch (token.kind) {
    case T::FinalKeyword: case T::AlwaysLatchKeyword: case T::CaseXKeyword:
    case T::ForceKeyword: case T::ReleaseKeyword: case T::BindKeyword:
    case T::DefParamKeyword: case T::SpecifyKeyword: case T::SpecParamKeyword:
    case T::TimeUnitKeyword: case T::TimePrecisionKeyword: case T::ConfigKeyword:
    case T::InterfaceKeyword: case T::ProgramKeyword: case T::TaskKeyword:
    case T::AssertKeyword: case T::AssumeKeyword: case T::CoverKeyword:
    case T::PropertyKeyword: case T::SequenceKeyword: case T::ClassKeyword:
      throw std::runtime_error("source form outside restricted profile: " +
                               std::string(token.rawText()));
    default: break;
    }
  }

  template<typename T> void handle(const T& node) {
    using K = slang::syntax::SyntaxKind;
    switch (node.kind) {
    case K::FinalBlock: case K::AlwaysLatchBlock:
    case K::ProceduralForceStatement: case K::ProceduralReleaseStatement:
    case K::BindDirective: case K::DefParam: case K::SpecifyBlock:
    case K::SpecparamDeclaration: case K::TimeUnitsDeclaration:
    case K::ConfigDeclaration: case K::InterfaceDeclaration:
    case K::ProgramDeclaration: case K::AnonymousProgram:
    case K::TaskDeclaration: case K::ClassDeclaration:
    case K::ImmediateAssertStatement: case K::ImmediateAssumeStatement:
    case K::ImmediateCoverStatement: case K::AssertPropertyStatement:
    case K::AssumePropertyStatement: case K::CoverPropertyStatement:
    case K::CoverSequenceStatement: case K::PropertyDeclaration:
    case K::SequenceDeclaration: case K::RestrictPropertyStatement:
    case K::ExpectPropertyStatement: case K::CovergroupDeclaration:
      throw std::runtime_error("source form outside restricted profile: " +
                               std::string(slang::syntax::toString(node.kind)));
    default: break;
    }
    this->visitDefault(node);
  }

  void handle(const slang::syntax::ModuleDeclarationSyntax& node) {
    using K = slang::syntax::SyntaxKind;
    // InterfaceDeclaration and ProgramDeclaration share ModuleDeclarationSyntax.
    if (node.kind == K::InterfaceDeclaration ||
        node.kind == K::ProgramDeclaration)
      throw std::runtime_error("source form outside restricted profile: " +
                               std::string(slang::syntax::toString(node.kind)));
    if (node.kind == K::ModuleDeclaration && reachableModules &&
        !reachableModules->count(&node))
      return;
    this->visitDefault(node);
  }

  void handle(const slang::syntax::AttributeSpecSyntax& node) {
    auto name = node.name.valueText();
    if (node.value || (name != "full_case" && name != "parallel_case"))
      throw std::runtime_error("attributes not admitted: only valueless full_case/parallel_case");
    // These synthesis hints do not change case kind, priority or completeness.
    this->visitDefault(node);
  }

  void handle(const slang::syntax::CaseStatementSyntax& node) {
    if (node.caseKeyword.kind == slang::parsing::TokenKind::CaseXKeyword)
      throw std::runtime_error("source form outside restricted profile: casex");
    this->visitDefault(node);
  }

  unsigned constHeaderDepth = 0;

  void checkConstHeader(const slang::syntax::SyntaxNode* node) {
    if (!node)
      return;
    ++constHeaderDepth;
    node->visit(*this);
    --constHeaderDepth;
  }

  void handle(const slang::syntax::IfGenerateSyntax& node) {
    checkConstHeader(node.condition);
    this->visitDefault(node);
  }

  void handle(const slang::syntax::LoopGenerateSyntax& node) {
    checkConstHeader(node.initialExpr);
    checkConstHeader(node.stopExpr);
    checkConstHeader(node.iterationExpr);
    this->visitDefault(node);
  }

  void handle(const slang::syntax::CaseGenerateSyntax& node) {
    checkConstHeader(node.condition);
    for (auto* item : node.items) {
      if (item->kind == slang::syntax::SyntaxKind::StandardCaseItem)
        checkConstHeader(&item->as<slang::syntax::StandardCaseItemSyntax>().expressions);
    }
    this->visitDefault(node);
  }

  void handle(const slang::syntax::VariableDimensionSyntax& node) {
    ++constHeaderDepth;
    this->visitDefault(node);
    --constHeaderDepth;
  }

  void handle(const slang::syntax::StructuredAssignmentPatternSyntax& node) {
    if (constHeaderDepth > 0) {
      using K = slang::syntax::SyntaxKind;
      for (auto* item : node.items) {
        auto k = item->key->kind;
        if (k != K::DefaultPatternKeyExpression &&
            k != K::IdentifierName &&
            !slang::syntax::DataTypeSyntax::isKind(k))
          throw std::runtime_error(
              "indexed assignment pattern unsupported in generate header or "
              "dimension (slang v9.1 bug)");
      }
    }
    this->visitDefault(node);
  }
};
} // namespace cyclith
