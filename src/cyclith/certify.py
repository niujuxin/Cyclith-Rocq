"""Fixed Rocq declarations and bounded checking before output publication."""

import contextlib
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import time
from functools import partial
from . import profile
from .schema import ROOT, METADATA_HELPERS, RenderedTerm, Rejected, require
from .policy import limits


def locations(design, message):
    seen = set()

    def spans(value):
        if isinstance(value, dict):
            if {"source_file", "begin_byte", "end_byte"} <= value.keys():
                file_id = value["source_file"].split("(")[1][:-1]
                location = (f'file {file_id} bytes '
                            f'{value["begin_byte"]}..{value["end_byte"]}')
                if location not in seen:
                    seen.add(location)
                    yield location
            for item in value.values():
                yield from spans(item)
        elif isinstance(value, list):
            for item in value:
                yield from spans(item)

    for name, rows in design.items():
        if not name.endswith("_table") or not isinstance(rows, dict):
            continue
        for key, row in rows.items():
            match = re.fullmatch(r"(\w+)\((\d+)\)", key)
            if match and re.search(r"\b" + match[1] + r"\s*\(?\s*" +
                                   match[2] + r"(?:%N)?\b", message):
                continuous = list(re.finditer(
                    r"ContinuousRow\s+\(" + re.escape(match[1]) + r"\s+" +
                    match[2] + r"(?:%N)?\)\s+(\d+)", message))
                if continuous and isinstance(row, dict):
                    items = row.get("instance_items", [])
                    for item in continuous:
                        index = int(item[1])
                        if index < len(items):
                            yield from spans(items[index])
                else:
                    annotations = row if isinstance(row, dict) else {}
                    origin = next((value for name, value in annotations.items()
                                   if name.endswith(("_origin", "_ann"))), row)
                    yield from spans(origin)


def render(term, certify=False):
    helpers = ""
    if isinstance(term, RenderedTerm):
        helpers = METADATA_HELPERS
        term = term.compact
    text = ("From Cyclith.IR Require Import IR.\n"
            "From Stdlib Require Import Ascii.\nImport ListNotations.\n"
            + helpers +
            "Definition imported_design : TypedDesign := " + term + ".\n")
    if certify:
        text += (
            "(* CYCLITH_PHASE static_check *)\n"
            "From Cyclith.Check Require Import Check.\n"
            "Local Open Scope string_scope.\n"
            "Theorem imported_design_valid : StaticValid imported_design.\n"
            "Proof. apply checkDesign_sound. vm_compute.\n"
            "  lazymatch goal with\n"
            '  | |- Err ?issue = Ok => idtac "DESIGN_ERROR" issue; fail "Design rejected"\n'
            "  | _ => reflexivity end. Qed.\n")
    return text.encode("utf-8")


def check(design, text, rocq, *, cpu_seconds=300, timeout=360, memory_mb=4096,
          kernel_check=False):
    """Check the exact source bytes in a private load path."""
    profiling = os.environ.get("CYCLITH_PROFILE") == "1"
    with tempfile.TemporaryDirectory(prefix="cyclith-certify-") as directory:
        folder = pathlib.Path(directory)
        flags = ["-Q", str(ROOT / "theories"), "Cyclith", "-Q", directory, ""]

        def run(action, *args, trace=None):
            log = folder / "rocq.log"
            started = time.monotonic()
            budget = partial(limits, cpu_seconds=cpu_seconds, memory_mb=memory_mb)
            command = [rocq, action, *args]
            rss = None
            with log.open("wb") as output:
                if profiling:
                    code, rss = profile.measure(command, output, timeout, budget=budget, trace=trace)
                else:
                    code = subprocess.run(command, stdout=output, stderr=subprocess.STDOUT,
                                          timeout=timeout, preexec_fn=budget).returncode
            output = log.read_text(encoding="utf-8", errors="replace")
            if profiling:
                if trace is not None:
                    profile.commands(output, trace, "import")
                profile.phase("kernel" if action == "check" else pathlib.Path(args[-1]).stem,
                              started, rss)
            if code:
                diagnostic = re.search(r"DESIGN_ERROR\s+(.*?)(?:\nFile |\nError:|\Z)", output, re.S)
                if diagnostic:
                    message = " ".join(diagnostic[1].split())
                    raise Rejected("; ".join([message, *locations(design, message)]))
                raise Rejected(f"{rocq} {action} failed ({code}): {output[-4000:]}")
            return output

        def compile_module(name, data):
            source = folder / (name + ".v")
            source.write_bytes(data)
            log = run("compile", *flags, str(source),
                      trace=data if name == "Certification" else None)
            require(source.with_suffix(".vo").is_file(), f"missing {name}.vo")
            expected = len(re.findall(rb"(?m)^Print Assumptions\s+", data))
            if expected > 0:
                require(expected > 0 and "Axioms:" not in log and
                        log.count("Closed under the global context") == expected,
                        f"incomplete assumption audit for {name}")
                if profiling:
                    print(f"CYCLITH_PHASE {name} Closed: {expected}",
                          file=sys.stderr, flush=True)
            return log

        compile_module("Certification", text)
        if kernel_check:
            run("check", "-silent", "-bytecode-compiler", "yes", *flags, "Certification")


def reject_aliases(outputs, inputs=()):
    paths = [pathlib.Path(p).absolute() for p in outputs]
    protected = [pathlib.Path(p).absolute() for p in inputs]
    require(len({p.resolve() for p in paths}) == len(paths), "output paths must be distinct")
    for i, path in enumerate(paths):
        require(not path.exists() or path.is_file(), "output must be a file")
        require(not path.is_symlink(), "output symlink forbidden")
        for other in paths[:i] + protected:
            require(path.resolve() != other.resolve() and
                    not (path.exists() and other.exists() and os.path.samefile(path, other)),
                    "output aliases input/output")


def publish(outputs, inputs=()):
    """Stage and fsync every result before replacing any destination."""
    reject_aliases(outputs, inputs)
    staged = []
    try:
        for name, data in outputs.items():
            path = pathlib.Path(name)
            path.parent.mkdir(parents=True, exist_ok=True)
            fd, temporary = tempfile.mkstemp(prefix="." + path.name + ".", dir=path.parent)
            staged.append((temporary, path))
            with os.fdopen(fd, "wb") as stream:
                stream.write(data)
                stream.flush()
                os.fsync(stream.fileno())
        reject_aliases(outputs, inputs)
        # Keep the old inodes until the last rename succeeds, so a late
        # replacement error cannot leave multiple outputs out of sync.
        backups = []
        replaced = 0
        with contextlib.ExitStack() as stack:
            for _, path in staged:
                backup = None
                if path.exists() and len(staged) > 1:
                    directory = stack.enter_context(tempfile.TemporaryDirectory(dir=path.parent))
                    backup = pathlib.Path(directory) / 'previous'
                    os.link(path, backup)
                backups.append(backup)
            try:
                for temporary, path in staged:
                    os.replace(temporary, path)
                    replaced += 1
            except OSError:
                for i in reversed(range(replaced)):
                    path = staged[i][1]
                    if backups[i] is None:
                        path.unlink()
                    else:
                        os.replace(backups[i], path)
                raise
    finally:
        for temporary, _ in staged:
            if os.path.exists(temporary):
                os.unlink(temporary)
