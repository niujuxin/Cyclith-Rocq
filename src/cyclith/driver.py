"""Snapshot sources, invoke the native elaborator, and publish checked artifacts."""

import argparse
import json
import os
import pathlib
import re
import subprocess
import tempfile
import time
from functools import partial
from .schema import BUILD_DIR, DEFAULT_MAX_NODES, check_schema, digest, load, read_envelope, require
from . import profile
from .policy import extract_includes, limits, source_gate, metadata
from .certify import check, publish, reject_aliases, render

MANIFEST = "cyclith-manifest-1"


def check_diagnostics(diagnostics):
    for diagnostic in diagnostics:
        code, severity = diagnostic["code"], diagnostic["severity"]
        require(severity not in {"error", "fatal"} and
                code not in {"ConstSysTaskIgnored", "DuplicateDefinition"},
                f'{code} ({severity}): {diagnostic["message"]}')
    return diagnostics


def manifest_include_dirs(manifest, directory):
    raw_dirs = manifest.get("include_dirs", [])
    require(isinstance(raw_dirs, list) and len(raw_dirs) <= 32,
            "include_dirs must be a list of at most 32 directories")
    dirs = []
    for entry in raw_dirs:
        require(isinstance(entry, str) and bool(entry) and "\0" not in entry,
                "invalid include directory")
        resolved = (directory / entry).resolve()
        require(resolved.is_dir(), "include directory not found: " + entry)
        dirs.append(resolved)
    return dirs


def resolve_includes(sources, include_dirs):
    """Recursively stage quoted relative headers found inside include_dirs."""
    if not include_dirs:
        return []
    staged = []
    seen = set()
    worklist = [(pathlib.PurePosixPath("."), None, data) for _, data in sources]
    while worklist:
        parent_rel, parent_inc_dir, current = worklist.pop(0)
        for rel in extract_includes(current):
            candidates = []
            if parent_inc_dir is not None and parent_rel != pathlib.PurePosixPath("."):
                sibling_rel = (parent_rel / rel).as_posix()
                candidates.append((sibling_rel, parent_inc_dir))
            for inc_dir in include_dirs:
                candidates.append((rel, inc_dir))
            for staged_rel, inc_dir in candidates:
                candidate = (inc_dir / staged_rel).resolve()
                if not candidate.is_relative_to(inc_dir):
                    raise ValueError("unadmitted include escape: " + staged_rel)
                if candidate.is_file():
                    if staged_rel not in seen:
                        seen.add(staged_rel)
                        require(len(staged) < 64, "include file limit")
                        require(candidate.stat().st_size <= 1024**2, "include byte limit")
                        data = candidate.read_bytes()
                        staged.append((staged_rel, candidate, data))
                        worklist.append((pathlib.PurePosixPath(staged_rel).parent, inc_dir, data))
                    break
    return staged


def manifest_sources(manifest, directory, *, return_includes=False):
    require(isinstance(manifest, dict) and
            {"version", "files", "top"} <= manifest.keys() and
            set(manifest) <= {"version", "files", "top", "units", "parameters", "defines", "include_dirs"},
            "manifest keys")
    require(manifest["version"] == MANIFEST and isinstance(manifest["top"], str) and
            0 < len(manifest["top"]) < 1024, "manifest version/top")
    files = manifest["files"]
    require(isinstance(files, list) and 0 < len(files) <= 32, "manifest needs 1..32 files")
    sources = []
    defines = manifest_defines(manifest)
    include_dirs = manifest_include_dirs(manifest, directory)
    for entry in files:
        require(isinstance(entry, dict) and set(entry) in ({"path"}, {"path", "sha256"}) and
                isinstance(entry["path"], str), "manifest file fields")
        path = (directory / entry["path"]).resolve()
        require(path.stat().st_size <= 1024**2, "source byte limit")
        data = path.read_bytes()
        if "sha256" in entry:
            require(digest(data) == entry["sha256"], "source hash mismatch")
        sources.append((path, data))
    includes = resolve_includes(sources, include_dirs)
    allow_includes = bool(include_dirs)
    # Compilation-unit macro definitions can be shared across ordered files and headers.
    all_texts = b"\n".join([*(data for _, data in sources), *(data for _, _, data in includes)])
    macro_names = re.findall(rb"`define\s+([A-Za-z_][A-Za-z_0-9$]*)", all_texts)
    all_macros = [*defines, *(name.decode() for name in macro_names)]
    for _, data in sources:
        source_gate(data, all_macros, allow_includes=allow_includes)
    for _, _, data in includes:
        source_gate(data, all_macros, allow_includes=True)
    units = manifest.get("units", [[i] for i in range(len(sources))])
    require(isinstance(units, list) and units and
            all(isinstance(unit, list) and unit for unit in units) and
            all(type(i) is int for unit in units for i in unit) and
            [i for unit in units for i in unit] == list(range(len(sources))),
            "ordered compilation units must partition files")
    parameters = manifest.get("parameters", [])
    require(isinstance(parameters, list) and len(parameters) <= 64, "top parameter limit")
    for parameter in parameters:
        require(isinstance(parameter, dict) and set(parameter) == {"name", "value"} and
                isinstance(parameter["name"], str) and
                re.fullmatch(r"[A-Za-z_][A-Za-z_0-9$]*", parameter["name"]) and
                isinstance(parameter["value"], str) and
                re.fullmatch(r"-?[0-9]+|[0-9]+'[sS]?[bBoOdDhH][0-9a-fA-F_xXzZ?]+",
                             parameter["value"]), "top parameter must be an integral literal")
    require(len({p["name"] for p in parameters}) == len(parameters), "duplicate top parameter")
    if return_includes:
        return sources, units, parameters, includes
    return sources, units, parameters


def manifest_defines(manifest):
    defines = manifest.get("defines", [])
    require(isinstance(defines, list) and len(defines) <= 64, "defines must be a list of at most 64 NAME[=VALUE] strings")
    names = []
    for definition in defines:
        require(isinstance(definition, str) and len(definition) <= 4096,
                "invalid macro definition")
        name, separator, value = definition.partition("=")
        require(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9$]*", name) is not None and
                not any(c in value for c in "`\n\r\0") and
                "/*" not in value and "//" not in value,
                "macro requires NAME[=VALUE] without directives or comments")
        names.append(name)
    require(len(set(names)) == len(names), "duplicate macro definition")
    return defines


def elaborate(top, sources, units, parameters, defines=(), includes=(), *,
              allow_includes=False, cpu_seconds=300, timeout=360, memory_mb=4096):
    executable = BUILD_DIR / "slang-elaborator"
    require(executable.is_file(), "build native worker first")
    build = load(BUILD_DIR / "identity.json")
    require(isinstance(build, dict) and set(build) ==
            {"compiler", "flags", "slang_libs"},
            "build identity keys")
    with tempfile.TemporaryDirectory(prefix="cyclith-import-", dir=BUILD_DIR) as directory:
        directory = pathlib.Path(directory)
        raw = directory / "native.json"
        args = [str(executable), top, str(raw)]
        if includes or allow_includes:
            inc_root = directory / "inc"
            inc_root.mkdir()
            for rel, _, data in includes:
                dest = inc_root / rel
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(data)
            args.extend(["--incdir", str(inc_root)])
        for unit in units:
            args.append("--unit")
            for index in unit:
                snapshot = directory / f"{index}.sv"
                snapshot.write_bytes(sources[index][1])
                args.append(str(snapshot))
        for parameter in parameters:
            args.extend(["--param", parameter["name"] + "=" + parameter["value"]])
        for definition in defines:
            args.extend(["--define", definition])
        log = directory / "stderr"
        with log.open("wb") as error:
            result = subprocess.run(args, stdout=subprocess.DEVNULL, stderr=error,
                                    timeout=timeout, preexec_fn=partial(limits,
                                        cpu_seconds=cpu_seconds, memory_mb=memory_mb))
        require(result.returncode == 0, "native rejection: " +
                log.read_bytes()[:4000].decode("utf-8", errors="replace"))
        require(raw.stat().st_size <= 16 * 1024**2, "native output size")
        envelope = load(raw)
    return envelope, executable, build


def json_bytes(value):
    return (json.dumps(value, ensure_ascii=False, separators=(",", ":")) + "\n").encode("utf-8")


def natural_integer(value):
    try:
        number = int(value)
    except ValueError as error:
        raise argparse.ArgumentTypeError("must be a non-negative integer") from error
    if number < 0 or str(number) != value:
        raise argparse.ArgumentTypeError("must be a non-negative integer")
    return number


def positive_integer(value):
    number = natural_integer(value)
    if number == 0:
        raise argparse.ArgumentTypeError("must be a positive integer")
    return number


def main():
    parser = argparse.ArgumentParser(description="Elaborate SystemVerilog to a Rocq TypedDesign")
    inputs = parser.add_mutually_exclusive_group(required=True)
    inputs.add_argument("--manifest", type=pathlib.Path)
    inputs.add_argument("--top")
    parser.add_argument("files", nargs="*")
    parser.add_argument("-P", action="append", default=[], metavar="NAME=VALUE")
    parser.add_argument("-D", action="append", default=[], metavar="NAME[=VALUE]")
    parser.add_argument("-I", "--incdir", action="append", default=[], metavar="DIR",
                        help="include search directory (repeatable)")
    parser.add_argument("--max-nodes", type=positive_integer, default=DEFAULT_MAX_NODES,
                        help=f"maximum IR constructor nodes (default {DEFAULT_MAX_NODES})")
    parser.add_argument("--cpu-seconds", type=positive_integer, default=300)
    parser.add_argument("--timeout", type=positive_integer, default=360)
    parser.add_argument("--memory-mb", type=positive_integer, default=4096)
    parser.add_argument("-o", default="Imported.v")
    parser.add_argument("--emit-json")
    parser.add_argument("--emit-meta")
    parser.add_argument("--certify", action="store_true")
    parser.add_argument("--emit-mtrs", action="store_true", help="emit and certify a native MTrs module")
    parser.add_argument("--kernel-check", action="store_true", help="run standalone rocq check before publishing")
    parser.add_argument("--clock", help="top input (default: infer from edge demands)")
    parser.add_argument("--polarity", choices=("rising", "falling"))
    parser.add_argument("--rounds", type=natural_integer, help="settling rounds (default 16)")
    parser.add_argument("--height", type=natural_integer, help="evaluation height (default 128)")
    parser.add_argument("--reset")
    parser.add_argument("--reset-neg", action="store_true")
    parser.add_argument("--rocq", default=os.environ.get("ROCQ", "rocq"))
    args = parser.parse_args()
    try:
        started = time.monotonic()
        certified = args.certify or args.emit_mtrs
        require(not args.kernel_check or certified,
                "--kernel-check requires --certify or --emit-mtrs")
        if args.emit_mtrs:
            require(not args.reset_neg or args.reset is not None, "--reset-neg requires --reset")
        else:
            require(args.clock is None and args.polarity is None and args.reset is None and
                    not args.reset_neg and args.rounds is None and args.height is None,
                    "MTrs options require --emit-mtrs")
        if args.manifest:
            require(not args.files and not args.P and not args.D and not args.incdir,
                    "manifest cannot be combined with sources, -P, -D or -I")
            manifest, directory = load(args.manifest), args.manifest.resolve().parent
        else:
            parameters = []
            for override in args.P:
                name, separator, value = override.partition("=")
                require(separator, "parameter requires NAME=VALUE")
                parameters.append({"name": name, "value": value})
            directory = pathlib.Path.cwd()
            manifest = {"version": MANIFEST, "top": args.top,
                        "files": [{"path": name} for name in args.files],
                        "parameters": parameters, "defines": args.D}
            if args.incdir:
                manifest["include_dirs"] = args.incdir
        check_schema()
        sources, units, parameters, includes = manifest_sources(
            manifest, directory, return_includes=True
        )
        protected = ([path for path, _ in sources] +
                     [path for _, path, _ in includes] +
                     ([args.manifest] if args.manifest else []))
        destinations = [name for name in (args.o, args.emit_json, args.emit_meta) if name]
        reject_aliases(destinations, protected)
        defines = manifest_defines(manifest)
        budgets = dict(cpu_seconds=args.cpu_seconds, timeout=args.timeout, memory_mb=args.memory_mb)
        allow_includes = bool(manifest.get("include_dirs"))
        envelope, exe, build = elaborate(
            manifest["top"], sources, units, parameters, defines, includes,
            allow_includes=allow_includes, **budgets
        )
        profile.phase("elaboration", started)
        require(isinstance(envelope, dict) and isinstance(envelope.get("design"), dict) and
                isinstance(envelope.get("diagnostics"), list), "invalid native envelope")
        check_diagnostics(envelope["diagnostics"])
        term = read_envelope(envelope, [len(data) for _, data in sources], compact_only=True, max_nodes=args.max_nodes)
        text = render(term, certified)
        if args.emit_mtrs:
            from .mtrs_emit import emit_mtrs
            text += emit_mtrs(envelope["design"], clock=args.clock, polarity=args.polarity,
                              rounds=16 if args.rounds is None else args.rounds,
                              height=128 if args.height is None else args.height,
                              reset=args.reset, reset_neg=args.reset_neg)
        outputs = {args.o: text}
        if certified:
            check(envelope["design"], text, args.rocq, **budgets, kernel_check=args.kernel_check)
        if args.emit_json:
            outputs[args.emit_json] = json_bytes(envelope)
        if args.emit_meta:
            meta = metadata(manifest["top"], sources, units, parameters, exe, build,
                            envelope["diagnostics"], defines, includes)
            outputs[args.emit_meta] = json_bytes(meta)
        publish(outputs, protected)
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError, RecursionError) as error:
        parser.exit(1, "import: " + str(error) + "\n")
