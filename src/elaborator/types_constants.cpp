#include "mapper.hpp"
#include "slang/ast/ASTVisitor.h"
#include "slang/ast/Compilation.h"
#include "slang/ast/EvalContext.h"
#include "slang/ast/expressions/LiteralExpressions.h"
#include "slang/ast/statements/LoopStatements.h"
#include "slang/ast/statements/MiscStatements.h"
#include "slang/ast/symbols/BlockSymbols.h"
#include "slang/ast/symbols/InstanceSymbols.h"
#include "slang/ast/symbols/MemberSymbols.h"
#include "slang/ast/symbols/VariableSymbols.h"
#include "slang/ast/types/AllTypes.h"
#include "slang/syntax/AllSyntax.h"
#include <algorithm>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
namespace cyclith {
Term Mapper::packed(const Type &t) {
  auto w = t.getBitWidth();
  if (!w || w > maxWidth)
    throw std::runtime_error("resource: width limit");
  return c("Build_PackedInfo",
           {pos(w), c(t.isSigned() ? "Signed" : "Unsigned"),
            c(t.isFourState() ? "DeclaredFourState" : "DeclaredTwoState")});
}

Term Mapper::type(const Type &t, unsigned depth) {
  if (depth > 64)
    throw std::runtime_error("resource: type depth");
  if (auto f = typeIds.find(&t); f != typeIds.end())
    return id("TyId", f->second);
  auto savedOwner = currentOwner;
  auto savedScope = currentScope;
  auto savedOccurrence = occurrenceContext;
  for (auto *scope = t.getParentScope(); scope;
       scope = scope->asSymbol().getParentScope()) {
    auto k = scope->asSymbol().kind;
    if (k == SymbolKind::InstanceBody || k == SymbolKind::Subroutine ||
        k == SymbolKind::GenerateBlock ||
        k == SymbolKind::GenerateBlockArray ||
        k == SymbolKind::StatementBlock)
      break;
    if (globalContexts.count(scope)) {
      currentOwner = globalContexts.at(scope).first;
      currentScope = globalContexts.at(scope).second;
      occurrenceContext = false;
      break;
    }
  }
  budget();
  auto n = types.size();
  typeIds[&t] = n;
  types.push_back(c("pending"));
  Term desc, org;
  if (t.kind == SymbolKind::TypeAlias) {
    auto &a = t.as<TypeAliasType>();
    org = symbolOrigin(t);
    auto def = newDefinition(std::string(t.name), "TypeDefinition", org);
    definitionIds[&t] = def;
    desc = c("TyAlias", {def, type(a.targetType.getType(), depth + 1)});
  } else if (t.kind == SymbolKind::PackedStructType) {
    auto &s = t.as<PackedStructType>();
    org = symbolOrigin(t);
    std::vector<Term> ids;
    for (auto &f : s.membersOfType<FieldSymbol>()) {
      auto fid = fieldsTable.size();
      fieldIds[&f] = fid;
      fieldsTable.push_back(c("pending"));
      auto ft = type(f.getType(), depth + 1);
      fieldsTable[fid] =
          pair(id("FldId", fid),
               c("Build_FieldDecl",
                 {id("TyId", n), str(f.name), ft, num(f.fieldIndex),
                  num(f.bitOffset), symbolOrigin(f)}));
      ids.push_back(id("FldId", fid));
    }
    if (ids.empty())
      throw std::runtime_error("empty packed struct");
    auto head = ids.front();
    ids.erase(ids.begin());
    desc = c("TyPackedStruct",
             {newDefinition(std::string(t.name), "TypeDefinition", org),
              ne(head, ids), packed(t)});
  } else if (t.kind == SymbolKind::EnumType) {
    auto &en = t.as<EnumType>();
    org = symbolOrigin(t);
    auto base = type(en.baseType, depth + 1);
    std::vector<Term> values;
    for (auto &v : en.values()) {
      enumValue(v);
      values.push_back(
          c("Build_EnumMember",
            {id("SymId", symbolIds.at(&v)), str(v.name),
             bits(v.getValue().integer()).args[0], symbolOrigin(v)}));
    }
    if (values.empty())
      throw std::runtime_error("empty enum");
    auto head = values.front();
    values.erase(values.begin());
    desc =
        c("TyEnum", {newDefinition(std::string(t.name), "TypeDefinition", org),
                     base, packed(t), ne(head, values)});
  } else if (t.kind == SymbolKind::PackedArrayType) {
    auto &a = t.as<PackedArrayType>();
    auto element = type(a.elementType, depth + 1);
    desc = c("TyPackedArray",
             {c("Build_DeclRange", {z(a.range.left), z(a.range.right)}),
              element, packed(t)});
    org = c("NoSourceOrigin", {c("FrontendComputedTypeOrigin")});
  } else if (t.kind == SymbolKind::FixedSizeUnpackedArrayType) {
    auto &a = t.as<FixedSizeUnpackedArrayType>();
    if (a.range.width() > 4096 || a.bitstreamWidth > 65536)
      throw std::runtime_error("resource: fixed array size");
    auto element = type(a.elementType, depth + 1);
    desc =
        c("TyUnpackedArray",
          {c("Build_DeclRange", {z(a.range.left), z(a.range.right)}), element});
    org = c("NoSourceOrigin", {c("FrontendComputedTypeOrigin")});
  } else if (t.kind == SymbolKind::ScalarType ||
             t.kind == SymbolKind::PredefinedIntegerType) {
    std::string atom, key;
    if (t.kind == SymbolKind::ScalarType) {
      auto k = t.as<ScalarType>().scalarKind;
      atom = k == ScalarType::Bit     ? "AtomBit"
             : k == ScalarType::Logic ? "AtomLogic"
                                      : "AtomReg";
    } else {
      switch (t.as<PredefinedIntegerType>().integerKind) {
      case PredefinedIntegerType::Byte:
        atom = "AtomByte";
        break;
      case PredefinedIntegerType::ShortInt:
        atom = "AtomShortint";
        break;
      case PredefinedIntegerType::Int:
        atom = "AtomInt";
        break;
      case PredefinedIntegerType::LongInt:
        atom = "AtomLongint";
        break;
      case PredefinedIntegerType::Integer:
        atom = "AtomInteger";
        break;
      case PredefinedIntegerType::Time:
        atom = "AtomTime";
        break;
      default:
        throw std::runtime_error("unsupported atomic type");
      }
    }
    desc =
        c("TyIntegral", {c("Build_AtomicIntegralInfo", {c(atom), packed(t)})});
    org = c("NoSourceOrigin",
            {c("BuiltinTypeOrigin",
               {str(atom + (t.isSigned() ? ":signed" : ":unsigned") +
                    (t.isFourState() ? ":4" : ":2"))})});
  } else
    throw std::runtime_error("unsupported type: " +
                             std::string(toString(t.kind)));
  types[n] = pair(id("TyId", n), c("Build_TypeEntry", {desc, org}));
  currentOwner = savedOwner;
  currentScope = savedScope;
  occurrenceContext = savedOccurrence;
  return id("TyId", n);
}

namespace {
struct DescendingIndexedPatternChecker
    : slang::ast::ASTVisitor<DescendingIndexedPatternChecker, true, true> {
  std::set<const Symbol *> visitedSymbols;
  std::set<const Expression *> visitedExprs;

  void checkExpr(const Expression *e) {
    if (e && visitedExprs.insert(e).second)
      e->visit(*this);
  }

  void handle(const StructuredAssignmentPatternExpression &p) {
    if (!p.indexSetters.empty() && p.type) {
      auto &t = p.type->getCanonicalType();
      if (t.kind == SymbolKind::PackedArrayType ||
          t.kind == SymbolKind::FixedSizeUnpackedArrayType) {
        auto r = t.kind == SymbolKind::FixedSizeUnpackedArrayType
                     ? t.as<FixedSizeUnpackedArrayType>().range
                     : t.as<PackedArrayType>().range;
        if (r.isLittleEndian())
          throw std::runtime_error(
              "indexed assignment pattern on descending array unsupported in "
              "constant expression (slang v9.1 bug)");
      }
    }
    visitDefault(p);
    for (auto *elem : p.elements())
      checkExpr(elem);
  }

  void handle(const NamedValueExpression &nv) {
    if ((nv.symbol.kind == SymbolKind::Parameter ||
         nv.symbol.kind == SymbolKind::EnumValue) &&
        visitedSymbols.insert(&nv.symbol).second)
      checkExpr(nv.symbol.as<ValueSymbol>().getInitializer());
  }

  void checkScopeMembers(const Scope &scope) {
    for (auto &m : scope.members()) {
      if (m.kind == SymbolKind::Variable || m.kind == SymbolKind::Parameter ||
          m.kind == SymbolKind::EnumValue) {
        if (visitedSymbols.insert(&m).second)
          checkExpr(m.as<ValueSymbol>().getInitializer());
      } else if (m.kind == SymbolKind::TransparentMember) {
        auto &wrapped = m.as<TransparentMemberSymbol>().wrapped;
        if (visitedSymbols.insert(&wrapped).second)
          checkExpr(wrapped.as<ValueSymbol>().getInitializer());
      } else if (m.kind == SymbolKind::StatementBlock) {
        if (visitedSymbols.insert(&m).second)
          checkScopeMembers(m.as<StatementBlockSymbol>());
      }
    }
  }

  void handle(const VariableDeclStatement &stmt) {
    if (visitedSymbols.insert(&stmt.symbol).second)
      checkExpr(stmt.symbol.getInitializer());
    visitDefault(stmt);
  }

  void handle(const BlockStatement &stmt) {
    if (stmt.blockSymbol && visitedSymbols.insert(stmt.blockSymbol).second)
      checkScopeMembers(*stmt.blockSymbol);
    visitDefault(stmt);
  }

  void handle(const ForLoopStatement &stmt) {
    for (auto *v : stmt.loopVars)
      if (v && visitedSymbols.insert(v).second)
        checkExpr(v->getInitializer());
    visitDefault(stmt);
  }

  void handle(const CallExpression &call) {
    visitDefault(call);
    if (!call.isSystemCall() && !call.thisClass() &&
        std::holds_alternative<const SubroutineSymbol *>(call.subroutine)) {
      if (auto *sub = std::get<const SubroutineSymbol *>(call.subroutine)) {
        if (visitedSymbols.insert(sub).second) {
          checkScopeMembers(*sub);
          sub->getBody().visit(*this);
        }
      }
    }
  }
};
} // namespace

void rejectSlangV91DescendingIndexedPattern(const Expression *e) {
  if (!e)
    return;
  DescendingIndexedPatternChecker checker;
  checker.checkExpr(e);
}

SVInt Mapper::staticInteger(const Expression &e) {
  rejectSlangV91DescendingIndexedPattern(&e);
  EvalContext ctx(ASTContext(*evaluationScope, LookupLocation::max));
  auto v = e.eval(ctx);
  if (!v.isInteger() || ctx.getAllDiagnostics().size())
    throw std::runtime_error("static evaluation failed");
  return v.integer();
}

Term Mapper::staticValue(const ConstantValue &v, unsigned depth) {
  if (depth > 64)
    throw std::runtime_error("static array depth");
  if (v.isInteger())
    return bits(v.integer());
  if (!v.isUnpacked() || v.elements().size() > 4096)
    throw std::runtime_error("unsupported static value");
  std::vector<Term> elements;
  for (auto &e : v.elements()) {
    budget();
    elements.push_back(staticValue(e, depth + 1));
  }
  return c("StaticElements", {list(elements)});
}

Term Mapper::bits(const SVInt &v) {
  std::vector<Term> xs;
  if (v.getBitWidth() > maxWidth)
    throw std::runtime_error("resource: constant width");
  for (bitwidth_t i = 0; i < v.getBitWidth(); i++) {
    switch (v[int32_t(i)].toChar()) {
    case '0':
      xs.push_back(c("Bit0"));
      break;
    case '1':
      xs.push_back(c("Bit1"));
      break;
    case 'x':
      xs.push_back(c("BitX"));
      break;
    case 'z':
      xs.push_back(c("BitZ"));
      break;
    default:
      throw std::runtime_error("invalid static bit");
    }
  }
  return c("StaticBits", {list(xs)});
}

uint64_t Mapper::count(const Expression &e) {
  auto v = staticInteger(e);
  auto n = v.as<int64_t>();
  if (!n || *n < 0 || *n > 4096)
    throw std::runtime_error("static count/range limit");
  return uint64_t(*n);
}

Term Mapper::constant(const Expression &e, const SVInt &v, Term ann) {
  return c("EConstant",
           {ann, c("Build_TypedConstant", {type(*e.type), bits(v)})});
}
} // namespace cyclith
