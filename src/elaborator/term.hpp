#pragma once
#include "json.hpp"
#include <cstdint>
#include <string>
#include <string_view>
#include <vector>
namespace cyclith {
struct Term {
  std::string tag, literal;
  std::vector<Term> args;
};

Term c(std::string tag, std::vector<Term> args = {});
Term num(uint64_t n);
Term z(int64_t n);
Term pos(uint64_t n);
Term str(std::string_view s);
Term boolean(bool b);
Term list(std::vector<Term> xs = {});
Term pair(Term a, Term b);
Term some(Term a);
Term none();
Term ne(Term head, std::vector<Term> tail = {});
Term id(std::string tag, uint64_t n);
void write_readable(JsonWriter &j, const Term &t, std::string_view expected_type);
} // namespace cyclith
