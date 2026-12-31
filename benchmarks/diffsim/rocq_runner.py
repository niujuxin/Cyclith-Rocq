#!/usr/bin/env python3
"""Execute certified Cyclith MTrs modules (*MTrs.v) via Rocq kernel vm_compute.

For every benchmark module <id>, this script:
  1. Compiles benchmarks/out/<Pascal>MTrs.v into benchmarks/diffsim/vo/<Pascal>MTrs.vo
     (leaving benchmarks/out/ untouched).
  2. Reads benchmarks/diffsim/stimuli/<id>.json.
  3. Parses Record Inputs, Record Outputs, and any Vector.t unpacked array
     DeclRange direction directly from benchmarks/out/<Pascal>MTrs.v.
  4. Generates benchmarks/diffsim/rocq_build/run_<id>.v invoking the certified
     definitions (runCompiledCycle <Mod>.compiled_cycle, <Mod>.zeroFlops,
     <Mod>.Build_Inputs, <Mod>.decodeOutputs, <Mod>.out_*) under Eval vm_compute.
  5. Parses the emitted per-cycle status (Done/Missing/Exhausted/Unsafe/Invalid)
     and Zmod.unsigned outputs into benchmarks/diffsim/rocq_traces/<id>.json.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import time
from typing import Any

BENCH_DIR = pathlib.Path(__file__).resolve().parent.parent
REPO_ROOT = BENCH_DIR.parent
DIFFSIM_DIR = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = BENCH_DIR / "manifest.json"
OUT_ROCQ_DIR = BENCH_DIR / "out"
STIMULI_DIR = DIFFSIM_DIR / "stimuli"
VO_DIR = DIFFSIM_DIR / "vo"
BUILD_DIR = DIFFSIM_DIR / "rocq_build"
TRACES_DIR = DIFFSIM_DIR / "rocq_traces"
THEORIES_DIR = REPO_ROOT / "theories"

ROCQ_BIN = os.environ.get("ROCQ", "rocq")
DEFAULT_TIMEOUT_S = 600

STATUS_CODES = {
    0: "Done",
    1: "DecodeFailed",
    2: "Missing",
    3: "Exhausted",
    4: "Unsafe",
    5: "Invalid",
}


def pascal_module_name(cid: str) -> str:
    parts = [p for p in re.split(r"[^A-Za-z0-9]+", cid) if p]
    name = "".join(p[:1].upper() + p[1:] for p in parts) + "MTrs"
    if not name or not name[0].isalpha():
        name = "B" + name
    return name


def parse_record_fields(mtrs_text: str, record_name: str) -> list[dict[str, Any]]:
    m = re.search(rf"Record\s+{record_name}\s*:=\s*\{{(.*?)\}}\.", mtrs_text, re.S)
    if not m:
        raise ValueError(f"Record {record_name} not found")
    fields: list[dict[str, Any]] = []
    for raw_line in m.group(1).splitlines():
        line = raw_line.strip().rstrip(";")
        if not line:
            continue
        fm = re.match(r"^([A-Za-z_][A-Za-z0-9_]*)\s*:\s*bits \(Z\.pos (\d+)%positive\)$", line)
        if fm:
            fields.append({
                "field": fm.group(1),
                "width": int(fm.group(2)),
                "array_len": None,
            })
            continue
        vm = re.match(
            r"^([A-Za-z_][A-Za-z0-9_]*)\s*:\s*Vector\.t \(bits \(Z\.pos (\d+)%positive\)\) (\d+)%nat$",
            line,
        )
        if vm:
            fields.append({
                "field": vm.group(1),
                "width": int(vm.group(2)),
                "array_len": int(vm.group(3)),
            })
            continue
        raise ValueError(f"Unsupported field type in Record {record_name}: {line}")
    return fields


def find_unpacked_decl_range(mtrs_text: str, port_name: str) -> tuple[int, int]:
    """Return (range_left, range_right) for a top-level unpacked array port."""
    pm = re.search(
        rf"Definition\s+port_{re.escape(port_name)}\s*:\s*SymbolId\s*:=\s*SymId\s+(\d+)%N\.",
        mtrs_text,
    )
    if not pm:
        raise ValueError(f"Could not find port_{port_name} in Module Ids")
    sym_id = pm.group(1)

    sm = re.search(
        rf'\(\(SymId {sym_id}%N\),\(Build_Symbol\s+\("{re.escape(port_name)}"%string\)\s+\(TyId (\d+)%N\)',
        mtrs_text,
    )
    if not sm:
        raise ValueError(f"Could not find TyId for SymId {sym_id} ({port_name})")
    ty_id = sm.group(1)

    tm = re.search(
        rf"\(\(TyId {ty_id}%N\),\(Build_TypeEntry\s+\(TyUnpackedArray\s+\(Build_DeclRange\s+\((-?\d+)%Z\)\s+\((-?\d+)%Z\)\)",
        mtrs_text,
    )
    if not tm:
        raise ValueError(f"Could not find TyUnpackedArray DeclRange for TyId {ty_id} ({port_name})")
    return int(tm.group(1)), int(tm.group(2))


def parse_hex_int(val: Any, width: int, context: str) -> int:
    if isinstance(val, int) and not isinstance(val, bool):
        n = val
    elif isinstance(val, str):
        n = int(val, 0)
    else:
        raise ValueError(f"{context}: expected hex string or int, got {val!r}")
    if n < 0 or n >= (1 << width):
        raise ValueError(f"{context}: value {hex(n)} out of range for width {width}")
    return n


def format_hex(val: int, width: int) -> str:
    digits = max(1, (width + 3) // 4)
    if val < 0 or val >= (1 << width):
        raise ValueError(f"Output value {val} out of range for width {width}")
    return f"0x{val:0{digits}x}"


def build_vector_expr(values: list[int], width: int) -> str:
    expr = f"(Vector.nil (bits (Z.pos {width}%positive)))"
    for v in reversed(values):
        expr = f"(Vector.cons (bits (Z.pos {width}%positive)) (bits.of_Z (Z.pos {width}%positive) {v}%Z) _ {expr})"
    return expr


def compile_vo_if_needed(mod_name: str, force: bool = False) -> tuple[bool, float, str]:
    VO_DIR.mkdir(parents=True, exist_ok=True)
    src_v = OUT_ROCQ_DIR / f"{mod_name}.v"
    dst_v = VO_DIR / f"{mod_name}.v"
    dst_vo = VO_DIR / f"{mod_name}.vo"

    if not src_v.is_file():
        return False, 0.0, f"missing source {src_v}"

    need = force or (not dst_vo.is_file())
    if not need:
        if (
            (not dst_v.is_file())
            or (dst_v.stat().st_mtime < src_v.stat().st_mtime)
            or (dst_vo.stat().st_mtime < dst_v.stat().st_mtime)
        ):
            need = True
    if not need:
        return True, 0.0, ""

    shutil.copy2(src_v, dst_v)
    cmd = [
        ROCQ_BIN, "compile",
        "-Q", str(THEORIES_DIR), "Cyclith",
        "-Q", str(VO_DIR), "",
        str(dst_v),
    ]
    t0 = time.monotonic()
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=DEFAULT_TIMEOUT_S)
    wall = time.monotonic() - t0
    if proc.returncode != 0:
        return False, wall, proc.stdout[-3000:]
    return True, wall, ""


def generate_driver_v(
    cid: str,
    mod_name: str,
    mtrs_text: str,
    in_fields: list[dict[str, Any]],
    out_fields: list[dict[str, Any]],
    stim_data: dict[str, Any],
    sequential: bool,
) -> tuple[pathlib.Path, list[tuple[str, int, int | None, bool]]]:
    BUILD_DIR.mkdir(parents=True, exist_ok=True)

    array_reverse: dict[str, bool] = {}
    for f in in_fields:
        if f["array_len"] is not None:
            pname = f["field"][3:]
            left, right = find_unpacked_decl_range(mtrs_text, pname)
            # Value.position reverses indices for descending ranges (left > right):
            # Vector index 0 corresponds to SV index `left`.
            # JSON stimuli store arrays in SV index order [0, 1, ..., N-1].
            if left > right:
                if right != 0 or left != f["array_len"] - 1:
                    raise ValueError(f"{cid}.{pname}: unexpected descending range [{left}:{right}] for len {f['array_len']}")
                array_reverse[pname] = True
            else:
                if left != 0 or right != f["array_len"] - 1:
                    raise ValueError(f"{cid}.{pname}: unexpected ascending range [{left}:{right}] for len {f['array_len']}")
                array_reverse[pname] = False

    cycles = int(stim_data["cycles"])
    raw_inputs = stim_data["inputs"]
    if len(raw_inputs) != cycles:
        raise ValueError(f"{cid}: cycles={cycles} but len(inputs)={len(raw_inputs)}")

    input_exprs: list[str] = []
    for t, row in enumerate(raw_inputs):
        args: list[str] = []
        for f in in_fields:
            fname = f["field"]
            if not fname.startswith("in_"):
                raise ValueError(f"{cid}: unexpected input field name {fname}")
            pname = fname[3:]
            if pname not in row:
                raise ValueError(f"{cid}: cycle {t} missing input port {pname!r}")
            w = f["width"]
            if f["array_len"] is None:
                val = parse_hex_int(row[pname], w, f"{cid}[{t}].{pname}")
                args.append(f"(bits.of_Z (Z.pos {w}%positive) {val}%Z)")
            else:
                alen = f["array_len"]
                raw_arr = row[pname]
                if not isinstance(raw_arr, list) or len(raw_arr) != alen:
                    raise ValueError(f"{cid}[{t}].{pname}: expected list of length {alen}, got {raw_arr!r}")
                vals = [parse_hex_int(v, w, f"{cid}[{t}].{pname}[{idx}]") for idx, v in enumerate(raw_arr)]
                if array_reverse[pname]:
                    vals = list(reversed(vals))
                args.append(build_vector_expr(vals, w))
        input_exprs.append(f"  ({mod_name}.Build_Inputs " + " ".join(args) + ")")

    out_meta: list[tuple[str, int, int | None, bool]] = []
    out_exprs: list[str] = []
    total_out_elems = 0
    for f in out_fields:
        fname = f["field"]
        if not fname.startswith("out_"):
            raise ValueError(f"{cid}: unexpected output field name {fname}")
        pname = fname[4:]
        if f["array_len"] is None:
            out_meta.append((pname, f["width"], None, False))
            out_exprs.append(f"[Zmod.unsigned ({mod_name}.{fname} o)]")
            total_out_elems += 1
        else:
            alen = f["array_len"]
            left, right = find_unpacked_decl_range(mtrs_text, pname)
            if left > right:
                if right != 0 or left != alen - 1:
                    raise ValueError(f"{cid}.{pname}: unexpected descending range [{left}:{right}] for len {alen}")
                rev = True
            else:
                if left != 0 or right != alen - 1:
                    raise ValueError(f"{cid}.{pname}: unexpected ascending range [{left}:{right}] for len {alen}")
                rev = False
            out_meta.append((pname, f["width"], alen, rev))
            out_exprs.append(f"List.map Zmod.unsigned (Vector.to_list ({mod_name}.{fname} o))")
            total_out_elems += alen

    inputs_list_lit = "[\n" + ";\n".join(input_exprs) + "\n]" if input_exprs else "[]"
    out_list_lit = "List.concat [\n  " + ";\n  ".join(out_exprs) + "\n]" if out_exprs else "[]"
    zero_outs_lit = "[" + "; ".join("0" for _ in range(total_out_elems)) + "]"
    next_state = "trsT s upd" if sequential else f"encodeState {mod_name}.zeroFlops"
    has_vector = (
        any(f["array_len"] is not None for f in in_fields)
        or any(f["array_len"] is not None for f in out_fields)
    )
    vec_import = "From Stdlib Require Vector.\n" if has_vector else ""

    driver_v = f"""(* Auto-generated differential simulation driver for {cid} ({mod_name}) *)
From Stdlib Require Import ZArith List Bool.
{vec_import}From Cyclith.Activation.Exec Require Import SzBits.
From Cyclith.Runtime Require Import Runtime.
Require {mod_name}.
Import ListNotations.
Local Open Scope Z_scope.

Definition eval_inputs : list {mod_name}.Inputs :=
{inputs_list_lit}.

Definition extract_outputs (o : {mod_name}.Outputs) : list Z :=
  {out_list_lit}.

Definition zero_outputs : list Z :=
  {zero_outs_lit}.

(* Status codes: 0=Done, 1=DecodeFailed, 2=Missing, 3=Exhausted, 4=Unsafe, 5=Invalid *)
Fixpoint go (xs : list {mod_name}.Inputs) (s : HMap) (acc : list (Z * list Z)) : list (Z * list Z) :=
  match xs with
  | [] => List.rev acc
  | di :: rest =>
      match runCompiledCycle {mod_name}.compiled_cycle (encodeState di) s with
      | Done (upd, outs) =>
          match {mod_name}.decodeOutputs outs with
          | Some o => go rest ({next_state}) ((0, extract_outputs o) :: acc)
          | None => go rest s ((1, zero_outputs) :: acc)
          end
      | Missing => go rest s ((2, zero_outputs) :: acc)
      | Exhausted => go rest s ((3, zero_outputs) :: acc)
      | Unsafe => go rest s ((4, zero_outputs) :: acc)
      | Invalid => go rest s ((5, zero_outputs) :: acc)
      end
  end.

Definition run_trace (inputs : list {mod_name}.Inputs) : list (Z * list Z) :=
  go inputs (encodeState {mod_name}.zeroFlops) [].

Definition trace_result : list (Z * list Z) :=
  Eval vm_compute in run_trace eval_inputs.

Set Printing Depth 100000.
Set Printing Width 100000.
Compute trace_result.
"""
    driver_path = BUILD_DIR / f"run_{cid}.v"
    driver_path.write_text(driver_v)
    return driver_path, out_meta


def parse_trace_stdout(stdout: str, out_meta: list[tuple[str, int, int | None, bool]], expected_cycles: int) -> tuple[list[str], list[bool], list[dict[str, Any]]]:
    m = re.search(r"=\s*(\[.*?\])\s*:\s*list\s+\(Z\s*\*\s*list\s+Z\)", stdout, re.S)
    if not m:
        raise ValueError(f"Could not parse Compute trace_result output:\n{stdout[-2000:]}")
    body = m.group(1)
    pairs = re.findall(r"\(\s*(\d+)\s*,\s*\[([^\]]*)\]\s*\)", body)
    if len(pairs) != expected_cycles:
        raise ValueError(f"Expected {expected_cycles} cycle tuples, parsed {len(pairs)}:\n{body[:1000]}")
    expected_elems = sum(alen if alen is not None else 1 for _, _, alen, _ in out_meta)
    statuses: list[str] = []
    safes: list[bool] = []
    outputs: list[dict[str, Any]] = []
    for t, (code_str, nums_str) in enumerate(pairs):
        code = int(code_str)
        status = STATUS_CODES.get(code, f"Unknown({code})")
        statuses.append(status)
        safes.append(code == 0)
        nums = [int(x.strip()) for x in nums_str.split(";") if x.strip()]
        if len(nums) != expected_elems:
            raise ValueError(f"Cycle {t}: expected {expected_elems} output elements, got {len(nums)} ({nums_str!r})")
        row: dict[str, Any] = {}
        pos = 0
        for pname, width, alen, rev in out_meta:
            if alen is None:
                row[pname] = format_hex(nums[pos], width)
                pos += 1
            else:
                vals = nums[pos : pos + alen]
                if rev:
                    vals = list(reversed(vals))
                row[pname] = [format_hex(v, width) for v in vals]
                pos += alen
        outputs.append(row)
    return statuses, safes, outputs


def run_one(entry: dict[str, Any], force_vo: bool = False) -> dict[str, Any]:
    cid = entry["id"]
    mod_name = pascal_module_name(cid)
    t_total = time.monotonic()
    TRACES_DIR.mkdir(parents=True, exist_ok=True)
    trace_path = TRACES_DIR / f"{cid}.json"

    try:
        ok_vo, vo_s, vo_err = compile_vo_if_needed(mod_name, force=force_vo)
        if not ok_vo:
            raise RuntimeError(f"rocq compile {mod_name}.v failed: {vo_err}")

        stim_path = STIMULI_DIR / f"{cid}.json"
        if not stim_path.is_file():
            raise FileNotFoundError(f"Missing stimulus {stim_path}")
        stim_data = json.loads(stim_path.read_text())

        mtrs_v = OUT_ROCQ_DIR / f"{mod_name}.v"
        mtrs_text = mtrs_v.read_text()
        in_fields = parse_record_fields(mtrs_text, "Inputs")
        out_fields = parse_record_fields(mtrs_text, "Outputs")

        driver_path, out_meta = generate_driver_v(
            cid=cid,
            mod_name=mod_name,
            mtrs_text=mtrs_text,
            in_fields=in_fields,
            out_fields=out_fields,
            stim_data=stim_data,
            sequential=bool(entry["sequential"]),
        )

        cmd = [
            ROCQ_BIN, "compile",
            "-Q", str(THEORIES_DIR), "Cyclith",
            "-Q", str(VO_DIR), "",
            "-Q", str(BUILD_DIR), "",
            str(driver_path),
        ]
        t_run = time.monotonic()
        proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=DEFAULT_TIMEOUT_S)
        run_s = time.monotonic() - t_run
        if proc.returncode != 0:
            raise RuntimeError(
                f"rocq compile run_{cid}.v failed (rc={proc.returncode}):\n"
                f"{(proc.stderr or proc.stdout)[-2500:]}"
            )

        statuses, safes, outputs = parse_trace_stdout(proc.stdout, out_meta, int(stim_data["cycles"]))
        status_counts: dict[str, int] = {}
        for st in statuses:
            status_counts[st] = status_counts.get(st, 0) + 1

        payload = {
            "id": cid,
            "module_name": mod_name,
            "engine": "vm_compute_compiled_cycle",
            "cycles": int(stim_data["cycles"]),
            "safe": safes,
            "result_statuses": statuses,
            "result_status_counts": status_counts,
            "outputs": outputs,
            "vo_compile_s": round(vo_s, 3),
            "eval_s": round(run_s, 3),
            "total_s": round(time.monotonic() - t_total, 3),
            "status": "ok",
            "error": None,
        }
        trace_path.write_text(json.dumps(payload, indent=2) + "\n")
        return {
            "id": cid,
            "status": "ok",
            "safe": sum(safes),
            "cycles": int(stim_data["cycles"]),
            "status_counts": status_counts,
            "vo_s": round(vo_s, 2),
            "eval_s": round(run_s, 2),
        }
    except Exception as exc:
        err = f"{type(exc).__name__}: {exc}"
        payload = {
            "id": cid,
            "module_name": mod_name,
            "engine": "vm_compute_compiled_cycle",
            "cycles": 0,
            "safe": [],
            "outputs": [],
            "status": "error",
            "error": err[:3000],
        }
        trace_path.write_text(json.dumps(payload, indent=2) + "\n")
        return {"id": cid, "status": "error", "error": err[:300]}


def main() -> None:
    ap = argparse.ArgumentParser(description="Run certified Cyclith MTrs traces via Rocq vm_compute.")
    ap.add_argument("--suite", choices=("all", "complete_designs", "misc"), default="all")
    ap.add_argument("--only", help="Comma-separated module IDs")
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--force-vo", action="store_true")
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

    t0 = time.monotonic()
    results: list[dict[str, Any]] = []
    if args.jobs <= 1:
        for entry in manifest:
            r = run_one(entry, force_vo=args.force_vo)
            results.append(r)
            if r["status"] == "ok":
                print(f"[OK ] {r['id']:26s} safe={r['safe']:3d}/{r['cycles']:<3d} vo={r['vo_s']:5.2f}s eval={r['eval_s']:5.2f}s", flush=True)
            else:
                print(f"[ERR] {r['id']:26s} {r['error']}", flush=True)
    else:
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            futs = [pool.submit(run_one, e, args.force_vo) for e in manifest]
            for fut in concurrent.futures.as_completed(futs):
                r = fut.result()
                results.append(r)
                if r["status"] == "ok":
                    print(f"[OK ] {r['id']:26s} safe={r['safe']:3d}/{r['cycles']:<3d} vo={r['vo_s']:5.2f}s eval={r['eval_s']:5.2f}s", flush=True)
                else:
                    print(f"[ERR] {r['id']:26s} {r['error']}", flush=True)

    ok_n = sum(1 for r in results if r["status"] == "ok")
    safe_n = sum(r.get("safe", 0) for r in results if r["status"] == "ok")
    cyc_n = sum(r.get("cycles", 0) for r in results if r["status"] == "ok")
    print(f"\nRocq vm_compute (CompiledCycle): {ok_n}/{len(results)} OK, safe={safe_n}/{cyc_n} in {time.monotonic() - t0:.1f}s")
    if ok_n != len(results):
        sys.exit(1)


if __name__ == "__main__":
    main()
