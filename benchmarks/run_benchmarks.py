#!/usr/bin/env python3
"""Run certified native MTrs generation for the Cyclith benchmark suite.

Usage (from repository root):
  python3 benchmarks/run_benchmarks.py [--only id1,id2] [--jobs 4]
                                       [--timeout 600] [--cpu-seconds 540]
                                       [--memory-mb 6144]
"""

from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys
import time
from typing import Any

BENCH_DIR = pathlib.Path(__file__).resolve().parent
REPO_ROOT = BENCH_DIR.parent
SOURCES_DIR = BENCH_DIR / "sources"
OUT_DIR = BENCH_DIR / "out"


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def pascal_module_name(cid: str) -> str:
    parts = [p for p in re.split(r"[^A-Za-z0-9]+", cid) if p]
    name = "".join(p[:1].upper() + p[1:] for p in parts) + "MTrs"
    if not name or not name[0].isalpha():
        name = "B" + name
    return name


def count_loc(files: list[pathlib.Path]) -> tuple[int, int]:
    raw = 0
    code = 0
    for f in files:
        lines = f.read_bytes().decode("utf-8", errors="replace").splitlines()
        raw += len(lines)
        for line in lines:
            s = line.strip()
            if s and not s.startswith("//"):
                code += 1
    return raw, code


def _walk_json_counts(design: dict[str, Any]) -> dict[str, Any]:
    """Extract structural metrics from the emitted IR JSON envelope['design']."""
    types_t = design.get("type_table", {})
    syms_t = design.get("symbol_table", {})
    funcs_t = design.get("function_table", {})
    pkgs_t = design.get("package_table", {})
    procs_t = design.get("process_table", {})
    ports_t = design.get("port_table", {})
    insts_t = design.get("instance_table", {})

    n_ports_in = 0
    n_ports_out = 0
    for row in ports_t.values() if isinstance(ports_t, dict) else ():
        if isinstance(row, dict) and row.get("port_owner") == "InstId(0)":
            if row.get("port_direction") == "PortInput":
                n_ports_in += 1
            elif row.get("port_direction") == "PortOutput":
                n_ports_out += 1

    n_seq_procs = 0
    n_comb_procs = 0
    for row in procs_t.values() if isinstance(procs_t, dict) else ():
        if not isinstance(row, dict):
            continue
        kw = str(row.get("process_keyword", ""))
        if kw in {"AlwaysFF", "AlwaysEdge"}:
            n_seq_procs += 1
        elif kw in {"AlwaysComb", "AlwaysImplicitStar", "AlwaysImplicitParenStar"}:
            n_comb_procs += 1

    n_cont = 0
    parents: dict[str, str | None] = {}
    for iid, row in insts_t.items() if isinstance(insts_t, dict) else ():
        if not isinstance(row, dict):
            continue
        parents[iid] = row.get("instance_parent")
        for item in row.get("instance_items", []) or []:
            if isinstance(item, dict) and item.get("kind") == "ContinuousItem":
                n_cont += 1

    max_depth = 0
    for iid in parents:
        d = 0
        cur = parents.get(iid)
        seen = {iid}
        while cur is not None and cur not in seen:
            seen.add(cur)
            d += 1
            cur = parents.get(cur)
        max_depth = max(max_depth, d)

    return {
        "num_types": len(types_t) if isinstance(types_t, dict) else 0,
        "num_instances": len(insts_t) if isinstance(insts_t, dict) else 0,
        "hierarchy_depth": max_depth,
        "num_symbols": len(syms_t) if isinstance(syms_t, dict) else 0,
        "num_ports_total": len(ports_t) if isinstance(ports_t, dict) else 0,
        "num_ports_in": n_ports_in,
        "num_ports_out": n_ports_out,
        "num_procs": len(procs_t) if isinstance(procs_t, dict) else 0,
        "num_seq_procs": n_seq_procs,
        "num_comb_procs": n_comb_procs,
        "num_continuous": n_cont,
        "num_functions": len(funcs_t) if isinstance(funcs_t, dict) else 0,
        "num_packages": len(pkgs_t) if isinstance(pkgs_t, dict) else 0,
    }


def _extract_peak_rss_from_time_stderr(stderr_text: str) -> tuple[int | None, str]:
    m = re.search(r"Maximum resident set size \(kbytes\):\s*(\d+)", stderr_text)
    if m:
        return int(m.group(1)), stderr_text[: stderr_text.find("\tCommand being timed:")].strip()
    return None, stderr_text.strip()


def run_cmd_with_rss(
    cmd: list[str], cwd: pathlib.Path, env: dict[str, str], timeout_s: int
) -> tuple[int, float, int | None, str, str]:
    has_gnu_time = pathlib.Path("/usr/bin/time").is_file()
    full_cmd = ["/usr/bin/time", "-v", *cmd] if has_gnu_time else cmd
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            full_cmd,
            cwd=cwd,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            timeout=timeout_s + 45,
        )
        wall = time.monotonic() - t0
        if has_gnu_time:
            rss_kb, clean_err = _extract_peak_rss_from_time_stderr(proc.stderr)
        else:
            rss_kb, clean_err = None, proc.stderr.strip()
        return proc.returncode, wall, rss_kb, proc.stdout.strip(), clean_err
    except subprocess.TimeoutExpired as exc:
        wall = time.monotonic() - t0
        err = (exc.stderr or b"").decode("utf-8", errors="replace") if isinstance(exc.stderr, bytes) else (exc.stderr or "")
        return -999, wall, None, "", f"runner timeout after {wall:.1f}s: {err[:300]}"


def build_cli_args(
    entry: dict[str, Any],
    out_file: pathlib.Path,
    json_file: pathlib.Path,
    meta_file: pathlib.Path,
    *,
    timeout: int,
    cpu_seconds: int,
    memory_mb: int,
) -> list[str]:
    eff_timeout = max(timeout, int(entry.get("timeout", 0)))
    eff_cpu = max(cpu_seconds, int(entry.get("cpu_seconds", 0)))
    eff_mem = max(memory_mb, int(entry.get("memory_mb", 0)))

    args = [
        sys.executable, "-B", "-m", "cyclith",
        "--top", entry["top"],
        *[str(SOURCES_DIR / f) for f in entry["files"]],
    ]
    for inc in entry.get("include_dirs", []):
        args.extend(["-I", str(SOURCES_DIR / inc)])
    for d in entry.get("defines", []):
        args.extend(["-D", d])
    for p in entry.get("parameters", []):
        args.extend(["-P", f'{p["name"]}={p["value"]}'])

    args.extend([
        "--emit-mtrs",
        "--kernel-check",
        "--rounds", str(entry.get("rounds", 16)),
        "--height", str(entry.get("height", 128)),
        "--timeout", str(eff_timeout),
        "--cpu-seconds", str(eff_cpu),
        "--memory-mb", str(eff_mem),
        "--emit-json", str(json_file),
        "--emit-meta", str(meta_file),
        "-o", str(out_file),
    ])
    if os.environ.get("ROCQ"):
        args.extend(["--rocq", os.environ["ROCQ"]])

    if entry.get("clock"):
        args.extend(["--clock", entry["clock"]])
    if entry.get("polarity"):
        args.extend(["--polarity", entry["polarity"]])
    if entry.get("reset"):
        args.extend(["--reset", entry["reset"]])
        if entry.get("reset_neg"):
            args.append("--reset-neg")
    return args


def verify_hashes(entry: dict[str, Any]) -> None:
    for rel, expected in entry.get("file_sha256s", {}).items():
        actual = sha256_file(SOURCES_DIR / rel)
        if actual != expected:
            raise RuntimeError(f"{entry['id']}: SHA-256 mismatch on {rel}: {actual} != {expected}")
    for rel, expected in entry.get("include_header_sha256s", {}).items():
        actual = sha256_file(SOURCES_DIR / rel)
        if actual != expected:
            raise RuntimeError(f"{entry['id']}: SHA-256 mismatch on header {rel}: {actual} != {expected}")


def run_one(
    entry: dict[str, Any],
    *,
    timeout: int,
    cpu_seconds: int,
    memory_mb: int,
) -> dict[str, Any]:
    cid = entry["id"]
    verify_hashes(entry)
    mod_name = pascal_module_name(cid)
    raw_loc, code_loc = count_loc([SOURCES_DIR / f for f in entry["files"]])

    OUT_DIR.mkdir(parents=True, exist_ok=True)
    out_v = OUT_DIR / f"{mod_name}.v"
    out_json = OUT_DIR / f"{cid}.json"
    out_meta = OUT_DIR / f"{cid}.meta.json"
    for p in (out_v, out_json, out_meta):
        if p.exists():
            p.unlink()

    eff_timeout = max(timeout, int(entry.get("timeout", 0)))
    env = dict(os.environ, PYTHONPATH=str(REPO_ROOT / "src"))
    cmd = build_cli_args(
        entry, out_v, out_json, out_meta,
        timeout=timeout, cpu_seconds=cpu_seconds, memory_mb=memory_mb,
    )
    rc, wall, rss_kb, stdout, stderr = run_cmd_with_rss(cmd, REPO_ROOT, env, eff_timeout)
    ok = rc == 0 and out_v.is_file() and out_json.is_file() and out_meta.is_file()

    ir_bytes = 0
    ir_sha = None
    ir_stats: dict[str, Any] = {}
    if out_json.is_file():
        jb = out_json.read_bytes()
        ir_bytes = len(jb)
        ir_sha = hashlib.sha256(jb).hexdigest()
        try:
            env_json = json.loads(jb.decode("utf-8"))
            ir_stats = _walk_json_counts(env_json.get("design", {}))
        except Exception as exc:
            ir_stats = {"parse_error": str(exc)}

    return {
        "id": cid,
        "module_name": mod_name,
        "repo": entry["repo"],
        "stars": entry["stars"],
        "commit": entry["commit"],
        "category": entry["category"],
        "language": entry["language"],
        "sequential": entry["sequential"],
        "raw_loc": raw_loc,
        "code_loc": code_loc,
        "rounds": int(entry.get("rounds", 16)),
        "height": int(entry.get("height", 128)),
        "sanitizations": entry.get("sanitizations", []),
        "sv_features": entry.get("sv_features", []),
        "parameters": entry.get("parameters", []),
        "clock": entry.get("clock"),
        "reset": entry.get("reset"),
        "reset_neg": entry.get("reset_neg", False),
        "notes": entry.get("notes", ""),
        "pass": ok,
        "kernel_check": ok,
        "rc": rc,
        "wall_s": round(wall, 3),
        "peak_rss_kb": rss_kb,
        "out_bytes": out_v.stat().st_size if out_v.is_file() else 0,
        "ir_json_bytes": ir_bytes,
        "ir_json_sha256": ir_sha,
        "ir_stats": ir_stats,
        "error": "" if ok else (stderr or stdout)[:500],
    }


def write_summary_md(results: list[dict[str, Any]], path: pathlib.Path) -> None:
    passed = sum(1 for r in results if r.get("pass"))
    n_seq = sum(1 for r in results if r.get("sequential"))
    n_comb = len(results) - n_seq
    n_hier = sum(1 for r in results if (r.get("ir_stats", {}).get("num_instances", 1) > 1))
    walls = [r["wall_s"] for r in results if r.get("pass")]
    rss_mbs = [r["peak_rss_kb"] / 1024 for r in results if r.get("pass") and r.get("peak_rss_kb")]
    med_wall = sorted(walls)[len(walls) // 2] if walls else 0.0
    max_wall = max(walls) if walls else 0.0
    med_rss = sorted(rss_mbs)[len(rss_mbs) // 2] if rss_mbs else 0.0
    max_rss = max(rss_mbs) if rss_mbs else 0.0

    lines = [
        "# Cyclith Benchmark Suite — Certification Summary",
        "",
        (
            f"Command: `Cyclith --emit-mtrs --kernel-check` | "
            f"Total: **{len(results)}** ({n_seq} seq / {n_comb} comb, {n_hier} multi-instance) | "
            f"Kernel-Certified PASS: **{passed}/{len(results)}**"
        ),
        "",
        (
            f"Certification time (per module): median **{med_wall:.2f}s**, max **{max_wall:.2f}s** | "
            f"Peak RSS: median **{med_rss:.0f} MB**, max **{max_rss:.0f} MB**"
        ),
        "",
        "| # | ID | Repo (Stars) | Category | Seq | Code LoC | Inst (Depth) | Ports (I/O) | Procs (S/C) | Cont | Funcs | Time (s) | RSS (MB) | Out (KB) | Sanitizations |",
        "|---:|---|---|---|:---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|",
    ]
    for i, r in enumerate(results, 1):
        st = r.get("ir_stats", {})
        inst = f"{st.get('num_instances', '?')} ({st.get('hierarchy_depth', '?')})"
        ports = f"{st.get('num_ports_in', '?')}/{st.get('num_ports_out', '?')}"
        procs = f"{st.get('num_seq_procs', '?')}/{st.get('num_comb_procs', '?')}"
        cont = str(st.get("num_continuous", "?"))
        funcs = str(st.get("num_functions", "?"))
        t_s = f"{r['wall_s']:.2f}" if r.get("pass") else f"FAIL({r.get('rc', '?')})"
        rss_s = f"{r['peak_rss_kb'] / 1024:.0f}" if r.get("peak_rss_kb") else "-"
        out_s = f"{r['out_bytes'] / 1024:.1f}" if r.get("out_bytes") else "-"
        san = ", ".join(r.get("sanitizations", [])) or "none"
        lines.append(
            f"| {i} | `{r['id']}` | `{r['repo']}` ({r['stars']:,}) | {r['category']} | "
            f"{'Y' if r['sequential'] else 'N'} | {r['code_loc']} | {inst} | {ports} | "
            f"{procs} | {cont} | {funcs} | {t_s} | {rss_s} | {out_s} | {san} |"
        )
    lines.append("")
    path.write_text("\n".join(lines))


def main() -> None:
    ap = argparse.ArgumentParser(description="Run certified MTrs generation for benchmarks/manifest.json.")
    ap.add_argument("--manifest", type=pathlib.Path, default=BENCH_DIR / "manifest.json")
    ap.add_argument("--only", help="Comma-separated benchmark IDs")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--timeout", type=int, default=600)
    ap.add_argument("--cpu-seconds", type=int, default=540)
    ap.add_argument("--memory-mb", type=int, default=6144)
    ap.add_argument("--results", type=pathlib.Path, default=BENCH_DIR / "results.json")
    ap.add_argument("--summary", type=pathlib.Path, default=BENCH_DIR / "SUMMARY.md")
    args = ap.parse_args()

    data = json.loads(args.manifest.read_text())
    entries = data["benchmarks"]
    if args.only:
        want = {x.strip() for x in args.only.split(",") if x.strip()}
        entries = [e for e in entries if e["id"] in want]
        if len(entries) != len(want):
            found = {e["id"] for e in entries}
            raise SystemExit(f"Unknown benchmark IDs: {sorted(want - found)}")

    def _run_idx(pair: tuple[int, dict[str, Any]]) -> tuple[int, dict[str, Any]]:
        idx, entry = pair
        print(f"[{idx:2d}/{len(entries)}] START {entry['id']} ({entry['repo']}, top={entry['top']})", flush=True)
        rec = run_one(
            entry,
            timeout=args.timeout,
            cpu_seconds=args.cpu_seconds,
            memory_mb=args.memory_mb,
        )
        status = "PASS" if rec["pass"] else f"FAIL({rec['rc']})"
        print(f"[{idx:2d}/{len(entries)}] DONE  {entry['id']:24s} -> {status} ({rec['wall_s']:.2f}s, {rec['out_bytes']/1024:.1f} KB)", flush=True)
        if not rec["pass"]:
            print(f"       ERR ({entry['id']}): {rec['error'][:240]}", flush=True)
        return idx, rec

    results_by_idx: dict[int, dict[str, Any]] = {}
    t_all = time.monotonic()
    if args.jobs <= 1:
        for pair in enumerate(entries, 1):
            idx, rec = _run_idx(pair)
            results_by_idx[idx] = rec
    else:
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            for idx, rec in pool.map(_run_idx, enumerate(entries, 1)):
                results_by_idx[idx] = rec

    results = [results_by_idx[i] for i in range(1, len(entries) + 1)]
    if not args.only:
        args.results.write_text(json.dumps({
            "version": data.get("version", "cyclith-benchmarks-1"),
            "engine": "cyclith",
            "mode": "mtrs",
            "jobs": args.jobs,
            "total_wall_s": round(time.monotonic() - t_all, 3),
            "total": len(results),
            "passed": sum(1 for r in results if r["pass"]),
            "results": results,
        }, indent=2) + "\n")
        write_summary_md(results, args.summary)
        print(f"\nWrote {args.results} and {args.summary}")
    passed = sum(1 for r in results if r["pass"])
    print(f"CYCLITH (--emit-mtrs --kernel-check): {passed}/{len(results)} PASS in {time.monotonic() - t_all:.1f}s")
    if passed != len(results):
        sys.exit(1)


if __name__ == "__main__":
    main()
