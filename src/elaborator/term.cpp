#include "term.hpp"
#include "generated/schema_table.hpp"
#include "slang/text/Json.h"
#include <algorithm>
#include <set>
#include <stdexcept>
namespace cyclith {
Term c(std::string tag, std::vector<Term> args) {
  return {std::move(tag), {}, std::move(args)};
}
Term num(uint64_t n) { return {"@N", std::to_string(n), {}}; }
Term z(int64_t n) { return {"@Z", std::to_string(n), {}}; }
Term pos(uint64_t n) {
  if (!n)
    throw std::runtime_error("zero packed width");
  return {"@positive", std::to_string(n), {}};
}
Term str(std::string_view s) { return {"@string", std::string(s), {}}; }
Term boolean(bool b) { return c(b ? "true" : "false"); }
Term list(std::vector<Term> xs) { return c("@list", std::move(xs)); }
Term pair(Term a, Term b) { return c("@pair", {std::move(a), std::move(b)}); }
Term some(Term a) { return c("Some", {std::move(a)}); }
Term none() { return c("None"); }
Term ne(Term head, std::vector<Term> tail) {
  return c("Build_NonEmpty", {std::move(head), list(std::move(tail))});
}
Term id(std::string tag, uint64_t n) { return c(std::move(tag), {num(n)}); }
static void require(bool condition, const std::string &message) {
  if (!condition)
    throw std::runtime_error("schema: " + message);
}

static std::string identifier(const Term &t, std::string_view type) {
  const auto &sig = signatures.at(t.tag);
  require(sig.result == type && sig.id && t.args.size() == 1 &&
              t.args[0].tag == "@N" && t.args[0].args.empty(),
          "invalid typed identifier " + t.tag);
  return t.tag + "(" + t.args[0].literal + ")";
}

// The expected type distinguishes an empty list from an empty table, and
// fixes the legal constructor and the meaning of every child before writing.
void write_readable(JsonWriter &j, const Term &t, std::string_view ty) {
  if (ty.starts_with('(') && ty.ends_with(')'))
    ty = ty.substr(1, ty.size() - 2);
  if (ty == "N" || ty == "positive" || ty == "Z" || ty == "string") {
    require(t.tag == "@" + std::string(ty) && t.args.empty(), "unexpected literal " + t.tag);
    if (ty == "string")
      j.writeValue(std::string_view(t.literal));
    else if (ty == "Z")
      j.writeValue(int64_t(std::stoll(t.literal)));
    else
      j.writeValue(uint64_t(std::stoull(t.literal)));
    return;
  }
  const auto split = ty.find(' ');
  const auto head = ty.substr(0, split);
  const auto sub = ty.substr(split + 1);
  if (head == "option") {
    if (t.tag == "None" && t.args.empty()) {
      j.writeNull();
    } else {
      require(t.tag == "Some" && t.args.size() == 1, "expected option");
      write_readable(j, t.args[0], sub);
    }
    return;
  }
  if (head == "list" || head == "NonEmpty") {
    j.startArray();
    const Term *tail = &t;
    if (head == "NonEmpty") {
      require(t.tag == "Build_NonEmpty" && t.args.size() == 2, "expected NonEmpty");
      write_readable(j, t.args[0], sub);
      tail = &t.args[1];
    }
    require(tail->tag == "@list", "expected list");
    for (const auto &item : tail->args)
      write_readable(j, item, sub);
    j.endArray();
    return;
  }
  if (head == "FiniteTable") {
    const auto at = sub.find(' ');
    require(at != std::string_view::npos && t.tag == "@list", "expected table");
    std::set<std::string> keys;
    j.startObject();
    for (const auto &row : t.args) {
      require(row.tag == "@pair" && row.args.size() == 2, "expected table row");
      auto key = identifier(row.args[0], sub.substr(0, at));
      require(keys.insert(key).second, "duplicate table key " + key);
      j.writeProperty(key);
      write_readable(j, row.args[1], sub.substr(at + 1));
    }
    j.endObject();
    return;
  }
  const auto &sig = signatures.at(t.tag);
  require(sig.result == ty, t.tag + " has wrong result type, expected " + std::string(ty));
  require(sig.args.size() == t.args.size(), t.tag + " argument count");
  if (sig.id) {
    j.writeValue(std::string_view(identifier(t, ty)));
  } else if (ty == "bool") {
    j.writeValue(t.tag == "true");
  } else if (t.args.empty()) {
    j.writeValue(std::string_view(t.tag));
  } else {
    j.startObject();
    if (!sig.record) {
      j.writeProperty("kind");
      j.writeValue(std::string_view(t.tag));
    }
    for (size_t i = 0; i < t.args.size(); ++i) {
      j.writeProperty(sig.keys.at(i));
      write_readable(j, t.args[i], sig.args[i]);
    }
    j.endObject();
  }
}
} // namespace cyclith
