#pragma once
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
    static constexpr char hex[] = "0123456789abcdef";
    text.push_back('"');
    for (unsigned char ch : value) {
      switch (ch) {
      case '"': text += "\\\""; break;
      case '\\': text += "\\\\"; break;
      case '\b': text += "\\b"; break;
      case '\f': text += "\\f"; break;
      case '\n': text += "\\n"; break;
      case '\r': text += "\\r"; break;
      case '\t': text += "\\t"; break;
      default:
        if (ch < 0x20) {
          text += "\\u00";
          text.push_back(hex[ch >> 4]);
          text.push_back(hex[ch & 0x0f]);
        } else {
          text.push_back(static_cast<char>(ch));
        }
        break;
      }
    }
    text.push_back('"');
  }
public:
  JsonWriter() { text.reserve(65536); }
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
