"""Source-wide restricted-profile gate and subprocess resource limits."""

import re
import resource
from .schema import ROOT, SRC, digest, require, Rejected


def limits(*, cpu_seconds=300, memory_mb=4096):
    resource.setrlimit(resource.RLIMIT_AS, (memory_mb * 1024**2, memory_mb * 1024**2))
    resource.setrlimit(resource.RLIMIT_CPU, (cpu_seconds, cpu_seconds))
    resource.setrlimit(resource.RLIMIT_FSIZE, (32 * 1024**2, 32 * 1024**2))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


_PATH_SPLIT_RE = re.compile(r"[/\\]")
_MACRO_RE = re.compile(r"`([A-Za-z_][A-Za-z_0-9$]*)")
_IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z_0-9$]*")
_INCLUDE_TARGET_RE = re.compile(r'[ \t]+"([^"\r\n\0]+)"')
_NETTYPE_ARG_RE = re.compile(r"[ \t]+([A-Za-z_][A-Za-z_0-9$]*)")
_DEFINE_RE = re.compile(r"`define\s+([A-Za-z_][A-Za-z_0-9$]*)")
_TRANSLATE_RE = re.compile(r"\btranslate[_ ]?(?:off|on)\b", re.I)
_PRAGMA_START_RE = re.compile(r"[\s*]*(?:synopsys|verilator|slang|pragma)\b", re.I)
_PRAGMA_LINE_RE = re.compile(r"\n[\s*]*(?:synopsys|verilator|slang|pragma)\b", re.I)


def safe_include_relpath(rel):
    require(isinstance(rel, str) and bool(rel) and "\0" not in rel and
            "\r" not in rel and "\n" not in rel, "unadmitted include path")
    require(not rel.startswith(("/", "\\")), "unadmitted include path: " + rel)
    parts = _PATH_SPLIT_RE.split(rel)
    require(all(part and part != ".." for part in parts), "unadmitted include path: " + rel)
    return "/".join(parts)


def extract_includes(data):
    """Return normalized relative paths from active-syntax `include "..." directives."""
    text = data.decode("utf-8")
    found = []
    i = 0
    while i < len(text):
        if text.startswith("//", i) or text.startswith("/*", i):
            block = text.startswith("/*", i)
            end = text.find("*/" if block else "\n", i + 2)
            require(not block or end >= 0, "unterminated comment")
            i = (len(text) if end < 0 else end + (2 if block else 0))
        elif text[i] == '"':
            i += 1
            while i < len(text) and text[i] != '"':
                if text[i] == "\\":
                    i += 1
                i += 1
            require(i < len(text), "unterminated string")
            i += 1
        elif text[i] == "\\":
            i += 1
            while i < len(text) and not text[i].isspace():
                i += 1
        elif text[i] == "`":
            if text.startswith("``", i) or text.startswith('`"', i):
                i += 2
                continue
            match = _MACRO_RE.match(text, i)
            if match is None:
                i += 1
                continue
            if match[1] == "include":
                inc_match = _INCLUDE_TARGET_RE.match(text, match.end())
                if inc_match is not None:
                    found.append(safe_include_relpath(inc_match[1]))
                    i = inc_match.end()
                    continue
            i = match.end()
        elif text[i].isalpha() or text[i] == "_":
            match = _IDENT_RE.match(text, i)
            i = match.end() if match is not None else i + 1
        else:
            i += 1
    return found


def source_gate(data, defines=(), *, allow_includes=False):
    require(len(data) <= 1024**2, "source byte limit")
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError as error:
        raise Rejected("source must be UTF-8") from error
    require("\0" not in text, "NUL source")
    # Only text safety and preprocessing access control live here. Language
    # constructs and attributes are reviewed on Slang's complete SyntaxTree.
    macros = set(definition.partition("=")[0] for definition in defines)
    macros.update({"__FILE__", "__LINE__"})
    macros.update(_DEFINE_RE.findall(text))
    directives = {"define", "undef", "ifdef", "ifndef", "elsif", "else", "endif"}
    forbidden_directives = {"timescale", "resetall",
        "celldefine", "endcelldefine", "unconnected_drive", "nounconnected_drive",
        "begin_keywords", "end_keywords", "line", "pragma", "undefineall",
        "default_decay_time", "default_trireg_strength", "delay_mode_distributed",
        "delay_mode_path", "delay_mode_unit", "delay_mode_zero", "uselib",
        "protect", "endprotect", "protected", "endprotected", "accelerate",
        "noaccelerate", "expand_vectornets", "noexpand_vectornets", "autoexpand_vectornets"}
    i = 0
    while i < len(text):
        if text.startswith("//", i) or text.startswith("/*", i):
            block = text.startswith("/*", i)
            end = text.find("*/" if block else "\n", i + 2)
            require(not block or end >= 0, "unterminated comment")
            if end < 0:
                end = len(text)
            require(
                not _TRANSLATE_RE.search(text, i + 2, end)
                and not _PRAGMA_START_RE.match(text, i + 2, end)
                and not _PRAGMA_LINE_RE.search(text, i + 2, end),
                "unadmitted comment directive",
            )
            i = end + (2 if block else 0)
        elif text[i] == '"':
            i += 1
            while i < len(text) and text[i] != '"':
                if text[i] == "\\":
                    i += 1
                i += 1
            require(i < len(text), "unterminated string")
            i += 1
        elif text[i] == "\\":
            i += 1
            while i < len(text) and not text[i].isspace():
                i += 1
        elif text[i] == "`":
            if text.startswith("``", i) or text.startswith('`"', i):
                i += 2
                continue
            match = _MACRO_RE.match(text, i)
            require(match is not None, "invalid preprocessing token")
            name = match[1]
            if name == "default_nettype":
                arg_match = _NETTYPE_ARG_RE.match(text, match.end())
                require(arg_match is not None and arg_match[1] in {"none", "wire"},
                        "unadmitted default_nettype")
                i = arg_match.end()
                continue
            if name == "include":
                require(allow_includes, "unadmitted preprocessing directive/macro: include")
                inc_match = _INCLUDE_TARGET_RE.match(text, match.end())
                require(inc_match is not None, "unadmitted include target")
                safe_include_relpath(inc_match[1])
                i = inc_match.end()
                continue
            require(name not in forbidden_directives and
                    (name in directives or name in macros),
                    "unadmitted preprocessing directive/macro: " + name)
            i = match.end()
        elif text[i].isalpha() or text[i] == "_":
            match = _IDENT_RE.match(text, i)
            require(match is not None, "unsupported identifier encoding")
            i = match.end()
        else:
            i += 1


def implementation_digest():
    paths = sorted((SRC / "cyclith").glob("*.py"))
    paths += sorted((SRC / "elaborator").glob("*.cpp"))
    paths += sorted((SRC / "elaborator").glob("*.hpp"))
    paths += [SRC / name for name in ("schema/constructors.json", "schema/emit_cpp_schema.py",
                                      "schema/schema_build.py")]
    paths.append(ROOT / "Makefile")
    return digest(b"".join(p.relative_to(ROOT).as_posix().encode() + b"\0" + p.read_bytes()
                           for p in paths))


def metadata(top, sources, units, parameters, executable, build, diagnostics, defines=(), includes=()):
    meta = {
        "top": top,
        "parameters": parameters,
        "defines": list(defines),
        "files": [{"path": str(path), "sha256": digest(data), "size": len(data)}
                  for path, data in sources],
        "units": units,
        "slang": {"build": build, "sha256": digest(executable.read_bytes())},
        "implementation_sha256": implementation_digest(),
        "diagnostics": diagnostics,
    }
    if includes:
        meta["includes"] = [
            {"relpath": rel, "path": str(path), "sha256": digest(data), "size": len(data)}
            for rel, path, data in includes
        ]
    return meta
