#!/usr/bin/env python3
"""Minimal non-functional boilerplate sanitizer for Cyclith evaluation benchmarks.

Only removes simulation/linter/verification boilerplate that does NOT change
synthesizable RTL logic, clocking, reset polarity/synchronicity, or dataflow:
  - `timescale / `resetall compiler directives
  - linter/synthesis comment directives (/* verilator ... */, // verilator ...,
    // pragma ..., // synopsys ...)
  - vendor attributes (* ... *) other than valueless full_case/parallel_case
  - `include lines for assertion headers (prim_assert*.svh, assertions.svh)
  - assertion macro calls (`ASSERT*, `ASSUME*, `COVER*) and immediate/SVA
    assert/assume/cover statements
  - simulation-only `initial $fatal(...)` / `initial $error(...)` lines
  - non-UTF-8 byte normalization inside comments (e.g., GBK comments)
"""

from __future__ import annotations

import re

_TIMESCALE_RE = re.compile(r"^[ \t]*`timescale\b[^\n]*$", re.MULTILINE)
_RESETALL_RE = re.compile(r"^[ \t]*`resetall\b[^\n]*$", re.MULTILINE)
_BLOCK_COMMENT_DIR_RE = re.compile(
    r"/\*\s*(?:verilator|synopsys|pragma|synthesis|translate_off|translate_on|altera|xilinx)\b.*?\*/",
    re.IGNORECASE | re.DOTALL,
)
_LINE_COMMENT_DIR_RE = re.compile(
    r"//[ \t]*(?:verilator|synopsys|pragma|synthesis|translate_off|translate_on)\b[^\n]*",
    re.IGNORECASE,
)
_ASSERT_INCLUDE_RE = re.compile(
    r'^[ \t]*`include\s+"(?:[^"]*/)?(?:prim_assert[^"]*|assertions\.svh|assert[^"]*\.svh)"[^\n]*$',
    re.MULTILINE,
)
# Standalone `ASSERT*(...) macros (single or balanced multi-line up to `;`)
_ASSERT_MACRO_START_RE = re.compile(
    r"^[ \t]*(?:`(?:ASSERT|ASSUME|COVER|ASSERT_INIT|ASSERT_KNOWN|ASSERT_NEVER|ASSERT_IF|ASSERT_PULSE|ASSERT_FINAL|ASSERT_FPV|ASSERT_RPT)[A-Z0-9_]*)\s*\(",
    re.MULTILINE,
)
_INITIAL_FATAL_RE = re.compile(
    r"^[ \t]*initial\s+\$(?:fatal|error|warning|info|display)\s*\([^;]*;[ \t]*$",
    re.MULTILINE,
)
# Vendor attributes (* ... *), preserving valueless full_case/parallel_case
# and NEVER matching `always @(*)` / `always @ (*)`.
_ATTR_RE = re.compile(r"(?<!@)(?<!@ )\(\*([^*]|\*(?!\)))*\*\)")
# `pragma translate_off ... `pragma translate_on blocks are handled by line comment replacement above
# Also handle `ifndef SYNTHESIS blocks in rare cases? NO — prefer -DSYNTHESIS when possible!
_PRAGMA_TRANS_BLOCK_RE = re.compile(
    r"//[ \t]*(?:pragma|synopsys|synthesis)[ \t]+translate_off\b.*?//[ \t]*(?:pragma|synopsys|synthesis)[ \t]+translate_on\b[^\n]*",
    re.IGNORECASE | re.DOTALL,
)
# Remove `assert property (...)` / `assert (...) else ...;` / `generate if (...) $error(...);`
_GEN_ERROR_RE = re.compile(
    r"^[ \t]*(?:if\s*\([^;\n]*\)\s*)?\$(?:error|fatal|warning|info)\s*\([^;]*;[ \t]*$",
    re.MULTILINE,
)
# Remove `label : assert (...) ...;` or `assert final (...) ...;`
_IMMEDIATE_ASSERT_RE = re.compile(
    r"^[ \t]*(?:[A-Za-z_][A-Za-z0-9_]*\s*:\s*)?(?:assert|assume|cover)(?:\s+final|\s+property)?\s*\(",
    re.MULTILINE,
)


def _strip_balanced_call_stmt(text: str, start_idx: int) -> tuple[str, int]:
    """From start of a call/statement with parens, skip through matching ')' and optional trailing ';'."""
    i = start_idx
    n = len(text)
    depth = 0
    seen_paren = False
    while i < n:
        ch = text[i]
        if ch == "(":
            depth += 1
            seen_paren = True
        elif ch == ")":
            depth -= 1
            if seen_paren and depth == 0:
                i += 1
                break
        i += 1
    # Consume optional `else ...;` or whitespace then `;`
    j = i
    while j < n and text[j] in " \t\r\n":
        j += 1
    if text[j : j + 4] == "else":
        # skip until `;`
        k = text.find(";", j)
        if k != -1:
            return text[:start_idx] + text[k + 1 :], k + 1
    if j < n and text[j] == ";":
        return text[:start_idx] + text[j + 1 :], j + 1
    return text[:start_idx] + text[i:], i


def sanitize_bytes(raw: bytes, *, strip_translate_off: bool = False) -> tuple[bytes, list[str]]:
    """Return (sanitized_bytes, sorted_tags)."""
    tags: set[str] = set()
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError:
        text = raw.decode("gb18030", errors="replace")
        tags.add("normalize_comment_encoding_utf8")

    def sub_tag(pattern: re.Pattern[str], repl: str, tag: str) -> None:
        nonlocal text
        new_text, count = pattern.subn(repl, text)
        if count:
            text = new_text
            tags.add(tag)

    sub_tag(_TIMESCALE_RE, "", "strip_timescale")
    sub_tag(_RESETALL_RE, "", "strip_resetall")

    if strip_translate_off:
        sub_tag(_PRAGMA_TRANS_BLOCK_RE, "", "strip_translate_off_block")

    # Block comment directives (e.g. /* verilator lint_off ... */)
    sub_tag(_BLOCK_COMMENT_DIR_RE, "", "strip_comment_directives")
    sub_tag(_LINE_COMMENT_DIR_RE, "", "strip_comment_directives")

    # Assertion header includes
    sub_tag(_ASSERT_INCLUDE_RE, "", "strip_assert_includes")

    # Balanced assertion macro invocations
    while True:
        m = _ASSERT_MACRO_START_RE.search(text)
        if not m:
            break
        line_start = text.rfind("\n", 0, m.start()) + 1
        prefix = text[line_start : m.start()]
        if "//" in prefix:
            break
        new_text, _ = _strip_balanced_call_stmt(text, m.start())
        if new_text == text:
            break
        text = new_text
        tags.add("strip_assertions")

    # Immediate/deferred/SVA assert/assume/cover statements (outside comments)
    search_pos = 0
    while True:
        m = _IMMEDIATE_ASSERT_RE.search(text, search_pos)
        if not m:
            break
        line_start = text.rfind("\n", 0, m.start()) + 1
        prefix = text[line_start : m.start()]
        if "//" in prefix:
            search_pos = m.end()
            continue
        new_text, _ = _strip_balanced_call_stmt(text, m.start())
        if new_text == text:
            search_pos = m.end()
            continue
        text = new_text
        tags.add("strip_assertions")
        search_pos = m.start()

    # Remove empty `initial begin end` (with optional comments/whitespace only)
    # left after stripping simulation assertions.
    _empty_init_re = re.compile(
        r"^[ \t]*initial\s+begin(?:[ \t]*//[^\n]*|\s)*end[ \t]*$",
        re.MULTILINE,
    )
    sub_tag(_empty_init_re, "", "strip_sim_only_checks")

    # Simulation-only initial $fatal / $error / $display
    sub_tag(_INITIAL_FATAL_RE, "", "strip_sim_only_checks")

    # Standalone elaboration $error/$fatal/$warning/$info (only single-line statements inside `if (...) $error(...);` or bare)
    sub_tag(_GEN_ERROR_RE, "", "strip_sim_only_checks")

    # Vendor attributes (* ... *) excluding valueless full_case / parallel_case
    # and excluding Verilog implicit sensitivity `always @(*)` / `always @ (*)`.
    def attr_repl(m: re.Match[str]) -> str:
        inner = m.group(0)[2:-2].strip()
        if not inner:
            return m.group(0)
        parts = [p.strip() for p in inner.split(",") if p.strip()]
        if parts and all(p in {"full_case", "parallel_case"} for p in parts):
            return m.group(0)
        tags.add("strip_vendor_attributes")
        return ""

    text = _ATTR_RE.sub(attr_repl, text)

    return text.encode("utf-8"), sorted(tags)
