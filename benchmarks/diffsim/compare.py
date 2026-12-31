#!/usr/bin/env python3
"""Formal differential comparator for Cyclith native MTrs vs RTL simulation.

Cross-checks all 40 modules in benchmarks/manifest.json:
  - benchmarks/diffsim/stimuli/<id>.json
  - benchmarks/diffsim/rtl_traces/<id>.json
  - benchmarks/diffsim/rocq_traces/<id>.json
against the port schemas in benchmarks/out/*MTrs.v, following
benchmarks/diffsim/CONTRACT.md.

Writes benchmarks/diffsim/results.json and prints a verification report.
"""

from __future__ import annotations

import argparse
import json
import pathlib
import re
import sys
from typing import Any

BENCH_DIR = pathlib.Path(__file__).resolve().parent.parent
MANIFEST_PATH = BENCH_DIR / "manifest.json"
ROCQ_OUT_DIR = BENCH_DIR / "out"
DIFFSIM_DIR = pathlib.Path(__file__).resolve().parent
STIMULI_DIR = DIFFSIM_DIR / "stimuli"
RTL_TRACES_DIR = DIFFSIM_DIR / "rtl_traces"
ROCQ_TRACES_DIR = DIFFSIM_DIR / "rocq_traces"
RESULTS_PATH = DIFFSIM_DIR / "results.json"


def pascal_module_name(cid: str) -> str:
    parts = [p for p in re.split(r"[^A-Za-z0-9]+", cid) if p]
    name = "".join(p[:1].upper() + p[1:] for p in parts) + "MTrs"
    if not name or not name[0].isalpha():
        name = "B" + name
    return name


def parse_rocq_type(ty_str: str) -> tuple[int, int | None]:
    s = " ".join(ty_str.strip().split())
    m_bits = re.fullmatch(r"bits \(Z\.pos (\d+)%positive\)", s)
    if m_bits:
        return int(m_bits.group(1)), None
    m_vec = re.fullmatch(r"Vector\.t \(bits \(Z\.pos (\d+)%positive\)\) (\d+)%nat", s)
    if m_vec:
        return int(m_vec.group(1)), int(m_vec.group(2))
    raise ValueError(f"Unsupported Rocq port type: {s!r}")


def parse_rocq_record(mtrs_v_path: pathlib.Path, record_name: str, prefix: str) -> list[dict[str, Any]]:
    txt = mtrs_v_path.read_text()
    m = re.search(rf"Record\s+{record_name}\s*:=\s*\{{(.*?)\}}\.", txt, re.S)
    if not m:
        raise ValueError(f"Could not find Record {record_name} in {mtrs_v_path}")
    ports: list[dict[str, Any]] = []
    for raw_line in m.group(1).splitlines():
        line = raw_line.strip().rstrip(";").strip()
        if not line:
            continue
        field_name, ty_str = (part.strip() for part in line.split(":", 1))
        if not field_name.startswith(prefix):
            raise ValueError(f"Unexpected field {field_name!r} in {record_name} of {mtrs_v_path}")
        width, arr_len = parse_rocq_type(ty_str)
        info: dict[str, Any] = {"name": field_name[len(prefix):], "width": width}
        if arr_len is not None:
            info["array_len"] = arr_len
        ports.append(info)
    return ports


def parse_hex_checked(val: Any, width: int, ctx: str) -> int:
    if not isinstance(val, str) or not val.lower().startswith("0x"):
        raise ValueError(f"{ctx}: expected hex string '0x...', got {val!r}")
    iv = int(val, 16)
    max_val = (1 << width) - 1
    if iv < 0 or iv > max_val:
        raise ValueError(f"{ctx}: value {val} ({iv}) out of {width}-bit unsigned range [0, {max_val}]")
    return iv


def compare_module(
    entry: dict[str, Any],
    stim_dir: pathlib.Path,
    rtl_dir: pathlib.Path,
    rocq_dir: pathlib.Path,
    max_mismatch_samples: int = 10,
) -> dict[str, Any]:
    cid = entry["id"]
    seq = bool(entry["sequential"])
    mtrs_v = ROCQ_OUT_DIR / f"{pascal_module_name(cid)}.v"

    expected_in_ports = parse_rocq_record(mtrs_v, "Inputs", "in_")
    expected_out_ports = parse_rocq_record(mtrs_v, "Outputs", "out_")
    out_port_map = {p["name"]: p for p in expected_out_ports}
    expected_out_names = set(out_port_map.keys())

    stim_path = stim_dir / f"{cid}.json"
    rtl_path = rtl_dir / f"{cid}.json"
    rocq_path = rocq_dir / f"{cid}.json"

    base: dict[str, Any] = {
        "id": cid,
        "suite": entry.get("suite", "misc"),
        "variant": entry.get("variant", "raw"),
        "top": entry["top"],
        "repo": entry["repo"],
        "category": entry["category"],
        "sequential": seq,
        "clock": entry.get("clock"),
        "polarity": entry.get("polarity"),
        "reset": entry.get("reset"),
        "reset_neg": bool(entry.get("reset_neg", False)),
        "diffsim_expected_unsafe_x": bool(entry.get("diffsim_expected_unsafe_x", False)),
        "diffsim_expected_missing_undriven": bool(entry.get("diffsim_expected_missing_undriven", False)),
        "num_input_ports": len(expected_in_ports),
        "num_output_ports": len(expected_out_ports),
        "output_bits_per_cycle": sum(
            p["width"] * (p["array_len"] if p.get("array_len") else 1) for p in expected_out_ports
        ),
    }

    missing = [str(p) for p in (stim_path, rtl_path, rocq_path) if not p.exists()]
    if missing:
        return {**base, "verdict": "MISSING", "error": f"Missing trace files: {missing}"}

    stim = json.loads(stim_path.read_text())
    rtl = json.loads(rtl_path.read_text())
    rocq = json.loads(rocq_path.read_text())

    base["simulator"] = rtl.get("simulator")
    base["rtl_timing"] = rtl.get("timing")
    base["rocq_engine"] = rocq.get("engine")
    base["rocq_vo_compile_s"] = rocq.get("vo_compile_s")
    base["rocq_eval_s"] = rocq.get("eval_s")
    base["seed"] = stim.get("seed")
    base["result_status_counts"] = rocq.get("result_status_counts")

    if rtl.get("status") != "ok":
        return {**base, "verdict": "RTL_ERROR", "error": rtl.get("error")}
    if rocq.get("status") != "ok":
        return {**base, "verdict": "ROCQ_ERROR", "error": rocq.get("error")}

    n_cycles = int(stim["cycles"])
    if (
        len(stim.get("inputs", [])) != n_cycles
        or int(rtl.get("cycles", -1)) != n_cycles
        or len(rtl.get("outputs", [])) != n_cycles
        or int(rocq.get("cycles", -1)) != n_cycles
        or len(rocq.get("outputs", [])) != n_cycles
        or len(rocq.get("safe", [])) != n_cycles
    ):
        return {
            **base,
            "verdict": "SCHEMA_ERROR",
            "error": (
                f"Cycle length mismatch: stim={n_cycles}/{len(stim.get('inputs', []))}, "
                f"rtl={rtl.get('cycles')}/{len(rtl.get('outputs', []))}, "
                f"rocq={rocq.get('cycles')}/{len(rocq.get('outputs', []))}/safe={len(rocq.get('safe', []))}"
            ),
        }

    done_cycles = 0
    non_done_cycles = 0
    clean_done_cycles = 0
    clean_done_matched = 0
    post_non_done_cycles = 0
    post_non_done_matched = 0
    non_done_matched = 0
    total_port_checks_clean = 0
    total_bit_checks_clean = 0

    clean_mismatches: list[dict[str, Any]] = []
    post_non_done_mismatches: list[dict[str, Any]] = []
    non_done_mismatches: list[dict[str, Any]] = []
    first_non_done_cycle: int | None = None
    schema_errors: list[str] = []

    state_clean = True
    port_seen_vals: dict[str, set[int]] = {p["name"]: set() for p in expected_out_ports}
    nonzero_output_cycles = 0
    output_vectors: set[tuple[Any, ...]] = set()

    for c in range(n_cycles):
        is_done = bool(rocq["safe"][c])
        rtl_row = rtl["outputs"][c]
        rocq_row = rocq["outputs"][c]

        if set(rtl_row.keys()) != expected_out_names:
            schema_errors.append(
                f"cycle {c}: RTL ports {sorted(rtl_row.keys())} != expected {sorted(expected_out_names)}"
            )
            break
        if set(rocq_row.keys()) != expected_out_names:
            schema_errors.append(
                f"cycle {c}: Rocq ports {sorted(rocq_row.keys())} != expected {sorted(expected_out_names)}"
            )
            break

        cycle_diffs: list[dict[str, Any]] = []
        cycle_nonzero = False
        vec_parts: list[Any] = []
        try:
            for p in expected_out_ports:
                pname = p["name"]
                w = p["width"]
                arr_len = p.get("array_len")
                if arr_len is not None:
                    r_list = rtl_row[pname]
                    q_list = rocq_row[pname]
                    if not (isinstance(r_list, list) and len(r_list) == arr_len):
                        raise ValueError(f"cycle {c} RTL {pname}: expected list len {arr_len}")
                    if not (isinstance(q_list, list) and len(q_list) == arr_len):
                        raise ValueError(f"cycle {c} Rocq {pname}: expected list len {arr_len}")
                    qvals = []
                    for idx in range(arr_len):
                        rv = parse_hex_checked(r_list[idx], w, f"cycle {c} RTL {pname}[{idx}]")
                        qv = parse_hex_checked(q_list[idx], w, f"cycle {c} Rocq {pname}[{idx}]")
                        qvals.append(qv)
                        port_seen_vals[pname].add(qv)
                        if qv != 0:
                            cycle_nonzero = True
                        if rv != qv:
                            cycle_diffs.append({
                                "port": f"{pname}[{idx}]",
                                "width": w,
                                "rtl": r_list[idx],
                                "rocq": q_list[idx],
                            })
                    vec_parts.append(tuple(qvals))
                else:
                    rv = parse_hex_checked(rtl_row[pname], w, f"cycle {c} RTL {pname}")
                    qv = parse_hex_checked(rocq_row[pname], w, f"cycle {c} Rocq {pname}")
                    port_seen_vals[pname].add(qv)
                    vec_parts.append(qv)
                    if qv != 0:
                        cycle_nonzero = True
                    if rv != qv:
                        cycle_diffs.append({
                            "port": pname,
                            "width": w,
                            "rtl": rtl_row[pname],
                            "rocq": rocq_row[pname],
                        })
        except ValueError as exc:
            schema_errors.append(str(exc))
            break

        output_vectors.add(tuple(vec_parts))
        if cycle_nonzero:
            nonzero_output_cycles += 1

        if is_done:
            done_cycles += 1
            if (not seq) or state_clean:
                clean_done_cycles += 1
                total_port_checks_clean += len(expected_out_ports)
                total_bit_checks_clean += base["output_bits_per_cycle"]
                if not cycle_diffs:
                    clean_done_matched += 1
                elif len(clean_mismatches) < max_mismatch_samples:
                    clean_mismatches.append({
                        "cycle": c,
                        "diffs": cycle_diffs,
                        "inputs": stim["inputs"][c],
                    })
            else:
                post_non_done_cycles += 1
                if not cycle_diffs:
                    post_non_done_matched += 1
                elif len(post_non_done_mismatches) < max_mismatch_samples:
                    post_non_done_mismatches.append({
                        "cycle": c,
                        "diffs": cycle_diffs,
                    })
        else:
            non_done_cycles += 1
            if first_non_done_cycle is None:
                first_non_done_cycle = c
            if not cycle_diffs:
                non_done_matched += 1
            elif len(non_done_mismatches) < max_mismatch_samples:
                non_done_mismatches.append({
                    "cycle": c,
                    "diffs": cycle_diffs,
                })
            if seq:
                state_clean = False

    if schema_errors:
        return {**base, "verdict": "SCHEMA_ERROR", "error": "; ".join(schema_errors[:5])}

    clean_mismatch_count = clean_done_cycles - clean_done_matched
    post_non_done_mismatch_count = post_non_done_cycles - post_non_done_matched
    non_done_mismatch_count = non_done_cycles - non_done_matched
    ports_with_activity = sum(1 for vals in port_seen_vals.values() if len(vals) > 1)

    non_done_statuses = {
        k for k, v in (rocq.get("result_status_counts") or {}).items()
        if k != "Done" and v > 0
    }

    if clean_mismatch_count > 0:
        verdict = "FAIL"
    elif (
        entry.get("diffsim_expected_unsafe_x", False)
        and non_done_cycles > 0
        and non_done_statuses == {"Unsafe"}
    ):
        verdict = "PASS_FAIL_CLOSED_X"
    elif (
        entry.get("diffsim_expected_missing_undriven", False)
        and non_done_cycles > 0
        and non_done_statuses == {"Missing"}
    ):
        verdict = "PASS_FAIL_CLOSED_UNDRIVEN"
    elif clean_done_cycles == 0:
        verdict = "NO_DONE_CYCLES"
    elif post_non_done_mismatch_count > 0:
        verdict = "PASS_CLEAN_WITH_POST_NONDONE_DIV"
    else:
        verdict = "PASS"

    return {
        **base,
        "verdict": verdict,
        "total_cycles": n_cycles,
        "done_cycles": done_cycles,
        "non_done_cycles": non_done_cycles,
        "done_rate": round(done_cycles / n_cycles, 4) if n_cycles else 0.0,
        "first_non_done_cycle": first_non_done_cycle,
        "clean_done_cycles": clean_done_cycles,
        "clean_done_matched": clean_done_matched,
        "clean_done_mismatches": clean_mismatch_count,
        "post_non_done_cycles": post_non_done_cycles,
        "post_non_done_matched": post_non_done_matched,
        "post_non_done_mismatches": post_non_done_mismatch_count,
        "non_done_matched": non_done_matched,
        "non_done_mismatches": non_done_mismatch_count,
        "total_port_checks": total_port_checks_clean,
        "total_bit_checks": total_bit_checks_clean,
        "nonzero_output_cycles": nonzero_output_cycles,
        "unique_output_vectors": len(output_vectors),
        "ports_with_activity": ports_with_activity,
        "clean_mismatch_samples": clean_mismatches,
        "post_non_done_mismatch_samples": post_non_done_mismatches,
        "non_done_mismatch_samples": non_done_mismatches,
    }


def _write_diffsim_summary(payload: dict[str, Any], path: pathlib.Path) -> None:
    totals = payload["summary"]
    mods = payload["modules"]
    lines = [
        "# Multi-Cycle Differential Simulation Summary",
        "",
        (
            f"100-cycle differential simulation comparing certified Cyclith `MTrs` modules "
            f"(executed inside the Rocq kernel via `vm_compute`) against Verilator "
            f"(`--x-initial 0 --x-assign 0`, pre-edge output sampling)."
        ),
        "",
        (
            f"- **Modules**: **{totals['modules_total']}** "
            f"(`PASS`: **{totals['verdicts'].get('PASS', 0)}**, "
            f"`PASS_FAIL_CLOSED_X`: **{totals['verdicts'].get('PASS_FAIL_CLOSED_X', 0)}**, "
            f"`PASS_FAIL_CLOSED_UNDRIVEN`: **{totals['verdicts'].get('PASS_FAIL_CLOSED_UNDRIVEN', 0)}**)"
        ),
        (
            f"- **Cycles**: **{totals['done_cycles']}/{totals['total_cycles']}** `Done` "
            f"(clean matched: **{totals['clean_done_matched']}/{totals['clean_done_cycles']}**, "
            f"mismatches: **{totals['clean_done_mismatches']}**)"
        ),
        (
            f"- **Checks**: **{totals['total_port_checks']:,}** port checks, "
            f"**{totals['total_bit_checks']:,}** bit checks, "
            f"**{totals['active_output_ports']}/{totals['total_output_ports']}** active output ports"
        ),
        "",
        "- `PASS_FAIL_CLOSED_X`: module executes an upstream `'bx` literal or out-of-bounds array index, so Rocq's fail-closed semantics returns `Unsafe` instead of silently coercing X to 0.",
        "- `PASS_FAIL_CLOSED_UNDRIVEN`: module depends on an upstream undriven `output reg` (`clint.raddr_o`), so Rocq's fail-closed semantics returns `Missing`.",
        "",
    ]
    for suite_name, title in [("complete_designs", "Complete Designs"), ("misc", "Misc Suite")]:
        sub = [r for r in mods if r.get("suite") == suite_name]
        if not sub:
            continue
        lines.extend([
            f"## {title} ({len(sub)} Modules)",
            "",
            "| ID | Variant | Repo | Kind | Verdict | Done | CleanMatch | Active Ports | Eval (s) |",
            "|---|---|---|:---:|---|---:|---:|---:|---:|",
        ])
        for r in sub:
            kind = "SEQ" if r["sequential"] else "COMB"
            tc = r.get("total_cycles", 0)
            dc = r.get("done_cycles", 0)
            cdc = r.get("clean_done_cycles", 0)
            cdm = r.get("clean_done_matched", 0)
            act = f"{r.get('ports_with_activity', 0)}/{r['num_output_ports']}"
            es = f"{r['rocq_eval_s']:.2f}" if r.get("rocq_eval_s") is not None else "-"
            lines.append(
                f"| `{r['id']}` | `{r.get('variant', 'raw')}` | `{r['repo']}` | {kind} | "
                f"{r['verdict']} | {dc}/{tc} | {cdm}/{cdc} | {act} | {es} |"
            )
        lines.append("")
    path.write_text("\n".join(lines))


def main() -> None:
    ap = argparse.ArgumentParser(description="Differential comparison of Verilator vs certified Cyclith MTrs traces.")
    ap.add_argument("--suite", choices=("all", "complete_designs", "misc"), default="all")
    ap.add_argument("--only", help="Comma-separated module IDs")
    ap.add_argument("--stim-dir", type=pathlib.Path, default=STIMULI_DIR)
    ap.add_argument("--rtl-dir", type=pathlib.Path, default=RTL_TRACES_DIR)
    ap.add_argument("--rocq-dir", type=pathlib.Path, default=ROCQ_TRACES_DIR)
    ap.add_argument("--out", type=pathlib.Path, default=RESULTS_PATH)
    ap.add_argument("--summary", type=pathlib.Path, default=DIFFSIM_DIR / "SUMMARY.md")
    args = ap.parse_args()

    manifest = [e for e in json.loads(MANIFEST_PATH.read_text())["benchmarks"] if e.get("expected_pass", True)]
    if args.suite != "all":
        manifest = [e for e in manifest if e.get("suite", "misc") == args.suite]
    if args.only:
        want = {x.strip() for x in args.only.split(",") if x.strip()}
        manifest = [e for e in manifest if e["id"] in want]
        if len(manifest) != len(want):
            found = {e["id"] for e in manifest}
            raise SystemExit(f"Unknown module IDs: {sorted(want - found)}")

    per_module = [
        compare_module(entry, args.stim_dir, args.rtl_dir, args.rocq_dir)
        for entry in manifest
    ]

    verdicts: dict[str, int] = {}
    for r in per_module:
        v = r["verdict"]
        verdicts[v] = verdicts.get(v, 0) + 1

    totals = {
        "modules_total": len(per_module),
        "verdicts": verdicts,
        "total_cycles": sum(r.get("total_cycles", 0) for r in per_module),
        "done_cycles": sum(r.get("done_cycles", 0) for r in per_module),
        "non_done_cycles": sum(r.get("non_done_cycles", 0) for r in per_module),
        "clean_done_cycles": sum(r.get("clean_done_cycles", 0) for r in per_module),
        "clean_done_matched": sum(r.get("clean_done_matched", 0) for r in per_module),
        "clean_done_mismatches": sum(r.get("clean_done_mismatches", 0) for r in per_module),
        "total_port_checks": sum(r.get("total_port_checks", 0) for r in per_module),
        "total_bit_checks": sum(r.get("total_bit_checks", 0) for r in per_module),
        "total_output_ports": sum(r.get("num_output_ports", 0) for r in per_module),
        "active_output_ports": sum(r.get("ports_with_activity", 0) for r in per_module),
    }

    payload = {
        "summary": totals,
        "modules": per_module,
    }
    if not args.only and args.suite == "all":
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(payload, indent=2) + "\n")
        _write_diffsim_summary(payload, args.summary)

    print(f"{'ID':26s} {'Kind':4s} {'Verdict':14s} {'Done':9s} {'CleanMatch':12s} {'Uniq':5s} {'Act':7s} {'Eval(s)':7s}")
    print("-" * 92)
    for r in per_module:
        kind = "SEQ" if r["sequential"] else "COMB"
        v = r["verdict"]
        tc = r.get("total_cycles", 0)
        dc = r.get("done_cycles", 0)
        cdc = r.get("clean_done_cycles", 0)
        cdm = r.get("clean_done_matched", 0)
        uniq = r.get("unique_output_vectors", 0)
        act = f"{r.get('ports_with_activity', 0)}/{r['num_output_ports']}"
        es = f"{r['rocq_eval_s']:.2f}" if r.get("rocq_eval_s") is not None else "-"
        print(f"{r['id']:26s} {kind:4s} {v:14s} {dc:4d}/{tc:<4d} {cdm:5d}/{cdc:<6d} {uniq:5d} {act:7s} {es:>7s}")
        if v != "PASS":
            if r.get("error"):
                print(f"   ERROR: {r['error'][:200]}")
            for sample in r.get("clean_mismatch_samples", [])[:3]:
                print(f"   MISMATCH @c={sample['cycle']}: {sample['diffs'][:3]}")

    print("-" * 92)
    print(
        f"TOTAL: {totals['modules_total']} modules | verdicts={totals['verdicts']} | "
        f"cycles={totals['total_cycles']} | done={totals['done_cycles']} | "
        f"clean_matched={totals['clean_done_matched']}/{totals['clean_done_cycles']} "
        f"(mismatches={totals['clean_done_mismatches']}) | "
        f"port_checks={totals['total_port_checks']} | "
        f"bit_checks={totals['total_bit_checks']}"
    )
    ok_total = (
        verdicts.get("PASS", 0)
        + verdicts.get("PASS_FAIL_CLOSED_X", 0)
        + verdicts.get("PASS_FAIL_CLOSED_UNDRIVEN", 0)
    )
    if ok_total != len(per_module):
        sys.exit(1)


if __name__ == "__main__":
    main()
