#pragma once
#include "slang/text/Json.h"
#include <cstdint>
#include <string>
#include <string_view>
#include <vector>
namespace cyclith {
class JsonWriter {
  std::string text;
  std::vector<bool> first;
  bool property = false;
  void prefix() {
    if (property) { property = false; return; }
    if (!first.empty()) {
      if (!first.back()) text += ',';
      first.back() = false;
    }
  }
  void quoted(std::string_view value) {
    slang::JsonWriter writer;
    writer.writeValue(value);
    text += writer.view();
  }
public:
  void startObject() { prefix(); text += '{'; first.push_back(true); }
  void endObject() { text += '}'; first.pop_back(); }
  void startArray() { prefix(); text += '['; first.push_back(true); }
  void endArray() { text += ']'; first.pop_back(); }
  void writeProperty(std::string_view key) { prefix(); quoted(key); text += ':'; property = true; }
  void writeValue(std::string_view value) { prefix(); quoted(value); }
  void writeValue(uint64_t value) { prefix(); text += std::to_string(value); }
  void writeValue(int64_t value) { prefix(); text += std::to_string(value); }
  void writeValue(bool value) { prefix(); text += value ? "true" : "false"; }
  void writeNull() { prefix(); text += "null"; }
  std::string_view view() const { return text; }
};
} // namespace cyclith
