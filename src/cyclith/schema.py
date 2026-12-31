"""Type-directed, data-only readable JSON codec; no RTL well-formedness checks."""

import hashlib
import json
import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parents[2]
SRC = ROOT / "src"
BUILD_DIR = ROOT / "build"
SCHEMA = json.loads((SRC / "schema/constructors.json").read_text())
SIG = SCHEMA["constructors"]
RECORD = {s["result"]: n for n, s in SIG.items() if "fields" in s}
IDS = {s["result"]: n for n, s in SIG.items()
       if s["result"].endswith("Id") and s["args"] == ["N"]}
FORMAT = "cyclith-ir-1"
DEFAULT_MAX_NODES = 1_000_000


class Rejected(ValueError):
    pass


def require(ok, message):
    if not ok:
        raise Rejected(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def pairs(items):
    result = {}
    for key, value in items:
        require(key not in result, "duplicate JSON key: " + key)
        result[key] = value
    return result


def load(path):
    path = pathlib.Path(path)
    require(path.stat().st_size <= 32 * 1024**2, "transport byte limit")

    def nonfinite(value):
        raise Rejected("nonfinite JSON: " + value)

    try:
        return json.loads(path.read_bytes(), object_pairs_hook=pairs,
                          parse_constant=nonfinite)
    except (RecursionError, UnicodeError, json.JSONDecodeError) as error:
        raise Rejected("invalid JSON/depth") from error


def check_schema():
    directory = ROOT / "theories/IR"
    files = sorted(directory.glob("*.v"))
    require(files, "missing IR schema sources")
    actual = digest(b"".join(p.name.encode() + b"\0" + p.read_bytes() for p in files))
    require(actual == SCHEMA["syntax_sha256"], "IR schema drift; regenerate schema")


def quote(text):
    return quote_bytes(text.encode("utf-8"))


def quote_bytes(data):
    """Render exact bytes, using literals only for printable ASCII runs.

    Rocq doubles quotes, but does not interpret backslash escapes. Keep all
    other bytes as explicit Ascii constructors (including UTF-8 code units).
    String.append and string literals reduce to the original constructor tree.
    """
    parts = []
    closings = 0
    index = 0
    while index < len(data):
        byte = data[index]
        if 32 <= byte <= 126:
            end = index + 1
            while end < len(data) and 32 <= data[end] <= 126:
                end += 1
            literal = '("' + data[index:end].decode("ascii").replace('"', '""') + '"%string)'
            if end == len(data):
                return "".join(parts) + literal + ")" * closings
            parts.append("(String.append " + literal + " ")
            closings += 1
            index = end
            continue
        bits = " ".join("true" if byte & (1 << bit) else "false" for bit in range(8))
        parts.append("(String (Ascii " + bits + ") ")
        closings += 1
        index += 1
    return "".join(parts) + '(""%string)' + ")" * closings


METADATA_HELPERS = """Module CyclithMetadata.
Definition anchor (s f b e : N) : SourceAnchor :=
  Build_SourceAnchor (SrcOccId s) (Build_SourceSpan (FlId f) b e).
Definition written (s f b e i : N) : Origin :=
  WrittenOrigin (anchor s f b e) (Some (InstId i)).
Definition node (n s f b e i : N) : NodeAnn :=
  Build_NodeAnn (OccId n) (written s f b e i).
Definition expr (n s f b e i t : N) : ExprAnn :=
  Build_ExprAnn (node n s f b e i) (TyId t).
End CyclithMetadata.
"""


class RenderedTerm(str):
    """A standalone term for existing clients, plus a fixed-helper rendering."""

    def __new__(cls, standalone, compact):
        term = super().__new__(cls, standalone)
        term.compact = compact
        return term


def metadata_term(value, ty):
    """Called only after recursive schema validation; never parse Rocq text."""
    prefix, suffix = [], []
    if ty == "ExprAnn":
        suffix = [value["result_type"]]
        value = value["node_ann"]
    if ty in {"ExprAnn", "NodeAnn"}:
        prefix = [value["occurrence"]]
        value = value["node_origin"]
    if ty in {"ExprAnn", "NodeAnn", "Origin"}:
        if value["kind"] != "WrittenOrigin" or value["instance"] is None:
            return None
        suffix.insert(0, value["instance"])
        value = value["anchor"]
    elif ty != "SourceAnchor":
        return None
    span = value["anchor_span"]
    numbers = [*prefix, value["source_occurrence"], span["source_file"],
               span["begin_byte"], span["end_byte"], *suffix]
    # Each identifier has already passed its exact, type-directed ID regexp.
    args = [str(n) if type(n) is int else n.split("(")[1][:-1] for n in numbers]
    name = {"ExprAnn": "expr", "NodeAnn": "node", "Origin": "written",
            "SourceAnchor": "anchor"}[ty]
    return "(CyclithMetadata." + name + " " + " ".join(n + "%N" for n in args) + ")"


_FILE_ID_RE = re.compile(r"\w+\((\d+)\)")
_ID_RES = {tag: re.compile(tag + r"\((0|[1-9][0-9]{0,6})\)") for tag in IDS.values()}


def _is_pair(value):
    return type(value) is tuple


def design_term(design, sizes=None, *, _compact=False, compact_only=False,
                max_nodes=DEFAULT_MAX_NODES):
    """Validate shape, resource bounds and byte spans, and emit only fixed syntax."""
    only_compact = _compact or compact_only
    count = 0

    def wrap(standalone, compact):
        if standalone == compact:
            return compact
        return (standalone, compact)

    def go(value, ty, depth=0):
        nonlocal count
        count += 1
        require(count <= max_nodes and depth <= 256, "constructor resource limit")
        ty = " ".join(ty.split())
        if ty.startswith("(list "):
            ty = ty[1:-1]
        if ty == "string":
            require(isinstance(value, str), "string required")
            require(len(value.encode("utf-8")) <= 65536, "string limit")
            return quote(value)
        if ty in {"N", "Z", "positive"}:
            require(type(value) is int, "integer limit/type")
            require(ty == "Z" or value >= 0, "negative unsigned integer")
            require(ty != "positive" or value > 0, "zero positive")
            if ty == "Z":
                require(-2**31 <= value < 2**31, "integer limit/type")
            else:
                require(0 <= value < 2**31, "integer limit/type")
            return "(" + str(value) + "%" + ty + ")"
        if ty == "bool":
            require(type(value) is bool, "boolean required")
            return "true" if value else "false"
        if ty in IDS:
            tag = IDS[ty]
            match = isinstance(value, str) and _ID_RES[tag].fullmatch(value)
            require(match, "expected " + tag)
            return "(" + tag + " " + match[1] + "%N)"
        head, _, sub = ty.partition(" ")
        if head == "option":
            if value is None:
                return "None"
            inner = go(value, sub, depth + 1)
            if _is_pair(inner):
                return ("(Some " + inner[0] + ")", "(Some " + inner[1] + ")")
            return "(Some " + inner + ")"
        if head in {"list", "NonEmpty"}:
            require(isinstance(value, list), "array required")
            items = [go(item, sub, depth + 1) for item in value]
            has_pair = False if only_compact else any(_is_pair(item) for item in items)
            if head == "list":
                if not has_pair:
                    return "[" + ";".join(items) + "]"
                s_items = [x[0] if _is_pair(x) else x for x in items]
                c_items = [x[1] if _is_pair(x) else x for x in items]
                return ("[" + ";".join(s_items) + "]", "[" + ";".join(c_items) + "]")
            require(items, "empty NonEmpty")
            if not has_pair:
                return "(Build_NonEmpty _ " + items[0] + " [" + ";".join(items[1:]) + "])"
            s_items = [x[0] if _is_pair(x) else x for x in items]
            c_items = [x[1] if _is_pair(x) else x for x in items]
            return ("(Build_NonEmpty _ " + s_items[0] + " [" + ";".join(s_items[1:]) + "])",
                    "(Build_NonEmpty _ " + c_items[0] + " [" + ";".join(c_items[1:]) + "])")
        if head == "FiniteTable":
            require(isinstance(value, dict), "ordered table required")
            key_type, value_type = sub.split()
            pairs_out = [(go(key, key_type, depth + 1), go(row, value_type, depth + 1))
                         for key, row in value.items()]
            has_pair = False if only_compact else any(_is_pair(k) or _is_pair(r) for k, r in pairs_out)
            if not has_pair:
                return "[" + ";".join("(" + k + "," + r + ")" for k, r in pairs_out) + "]"
            s_rows = ["(" + (k[0] if _is_pair(k) else k) + "," +
                      (r[0] if _is_pair(r) else r) + ")" for k, r in pairs_out]
            c_rows = ["(" + (k[1] if _is_pair(k) else k) + "," +
                      (r[1] if _is_pair(r) else r) + ")" for k, r in pairs_out]
            return ("[" + ";".join(s_rows) + "]", "[" + ";".join(c_rows) + "]")
        if isinstance(value, str):
            require(value in SIG and SIG[value]["result"] == ty and not SIG[value]["args"],
                    "invalid enum " + ty)
            return value
        require(isinstance(value, dict), "object required for " + ty)
        tag = RECORD.get(ty, value.get("kind"))
        require(isinstance(tag, str) and tag in SIG and SIG[tag]["result"] == ty,
                "invalid kind for " + ty)
        spec = SIG[tag]
        keys = spec.get("fields") or spec.get("params")
        require(keys is not None and set(value) == set(keys) | (set() if ty in RECORD else {"kind"}),
                "missing or unknown fields in " + tag)
        args = [go(value[key], arg, depth + 1)
                for key, arg in zip(keys, spec["args"], strict=True)]
        if ty == "SourceSpan":
            begin, end = value["begin_byte"], value["end_byte"]
            require(begin <= end, "reversed span")
            if sizes is not None:
                file_id = int(_FILE_ID_RE.fullmatch(value["source_file"])[1])
                require(file_id < len(sizes) and end <= sizes[file_id], "span bounds")
        compact = None
        if ty in {"ExprAnn", "NodeAnn", "Origin", "SourceAnchor"}:
            compact = metadata_term(value, ty)
            if only_compact and compact is not None:
                return compact
        has_pair = any(_is_pair(a) for a in args)
        if not has_pair:
            standalone = "(" + tag + (" " + " ".join(args) if args else "") + ")"
            if only_compact or compact is None:
                return standalone
            return wrap(standalone, compact)
        s_args = [x[0] if _is_pair(x) else x for x in args]
        standalone = "(" + tag + (" " + " ".join(s_args) if s_args else "") + ")"
        if compact is not None:
            return wrap(standalone, compact)
        c_args = [x[1] if _is_pair(x) else x for x in args]
        compact = "(" + tag + (" " + " ".join(c_args) if c_args else "") + ")"
        return wrap(standalone, compact)

    term = go(design, "TypedDesign")
    if _compact:
        return term
    if compact_only:
        return RenderedTerm(term, term)
    if _is_pair(term):
        return RenderedTerm(term[0], term[1])
    return RenderedTerm(term, term)


def diagnostic_shape(diagnostics):
    require(isinstance(diagnostics, list), "diagnostics must be a list")
    for diagnostic in diagnostics:
        require(isinstance(diagnostic, dict) and set(diagnostic) ==
                {"code", "severity", "message"}, "diagnostic fields")
        require(all(isinstance(value, str) for value in diagnostic.values()),
                "diagnostic strings required")
        code, severity = diagnostic["code"], diagnostic["severity"]
        require(bool(code) and severity in {"note", "warning", "error", "fatal"},
                "diagnostic code/severity")


def read_envelope(value, sizes=None, *, compact_only=False, max_nodes=DEFAULT_MAX_NODES):
    require(isinstance(value, dict) and set(value) ==
            {"format", "syntax_sha256", "design", "diagnostics"}, "envelope keys")
    require(value["format"] == FORMAT and value["syntax_sha256"] == SCHEMA["syntax_sha256"],
            "schema version")
    diagnostic_shape(value["diagnostics"])
    return design_term(value["design"], sizes, compact_only=compact_only, max_nodes=max_nodes)
