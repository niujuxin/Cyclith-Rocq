#!/usr/bin/env python3
"""Verilator multi-cycle RTL runner for Cyclith benchmark differential simulation.

Reads benchmarks/diffsim/stimuli/<id>.json and writes
benchmarks/diffsim/rtl_traces/<id>.json for all 40 modules in
benchmarks/manifest.json. Uses Verilator with `--x-initial 0 --x-assign 0`.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import pathlib
import re
import subprocess
import sys
import traceback
from typing import Any

BENCH_DIR = pathlib.Path(__file__).resolve().parent.parent
SOURCES_DIR = BENCH_DIR / "sources"
MANIFEST_PATH = BENCH_DIR / "manifest.json"
ROCQ_OUT_DIR = BENCH_DIR / "out"
DIFFSIM_DIR = pathlib.Path(__file__).resolve().parent
STIMULI_DIR = DIFFSIM_DIR / "stimuli"
TRACES_DIR = DIFFSIM_DIR / "rtl_traces"
BUILD_DIR = DIFFSIM_DIR / "rtl_build"

VERILATOR_BIN = os.environ.get("VERILATOR", "verilator")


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
            raise ValueError(f"Expected field starting with {prefix!r}, got {field_name!r} in {mtrs_v_path}")
        width, arr_len = parse_rocq_type(ty_str)
        info: dict[str, Any] = {"name": field_name[len(prefix):], "width": width}
        if arr_len is not None:
            info["array_len"] = arr_len
        ports.append(info)
    return ports


def fmt_hex(value: int, width: int) -> str:
    mask = (1 << width) - 1
    hex_digits = (width + 3) // 4
    return f"0x{(value & mask):0{hex_digits}x}"


def parse_verilator_ports(header_path: pathlib.Path) -> tuple[dict[str, dict[str, Any]], dict[str, dict[str, Any]]]:
    """Parse VL_IN*/VL_OUT* declarations from V<top>.h."""
    inputs: dict[str, dict[str, Any]] = {}
    outputs: dict[str, dict[str, Any]] = {}
    pat_scalar = re.compile(r"^(VL_IN|VL_OUT)(8|16|64|W)?\(&([A-Za-z0-9_]+),\s*(\d+),\s*(\d+)(?:,\s*(\d+))?\);$")
    pat_array = re.compile(r"^(VL_IN|VL_OUT)(8|16|64|W)?\(\(&([A-Za-z0-9_]+)\)\[(\d+)\],\s*(\d+),\s*(\d+)(?:,\s*(\d+))?\);$")
    for raw in header_path.read_text().splitlines():
        s = raw.strip()
        m = pat_scalar.match(s)
        if m:
            direction, kind, name, msb, lsb, words = m.groups()
            width = int(msb) - int(lsb) + 1
            info = {"name": name, "kind": kind or "32", "width": width, "array_len": None, "words": int(words) if words else None}
            (inputs if direction == "VL_IN" else outputs)[name] = info
            continue
        m = pat_array.match(s)
        if m:
            direction, kind, name, arr_len, msb, lsb, words = m.groups()
            width = int(msb) - int(lsb) + 1
            info = {"name": name, "kind": kind or "32", "width": width, "array_len": int(arr_len), "words": int(words) if words else None}
            (inputs if direction == "VL_IN" else outputs)[name] = info
            continue
        if s.startswith("VL_IN") or s.startswith("VL_OUT"):
            raise ValueError(f"Unrecognized Verilator port declaration in {header_path}: {s}")
    return inputs, outputs


def cpp_ident(name: str) -> str:
    return name


def cpp_mask(width: int) -> str:
    if width >= 64:
        return "UINT64_MAX"
    return f"((1ULL << {width}) - 1ULL)"


def cpp_type(kind: str) -> str:
    return {"8": "CData", "16": "SData", "32": "IData", "64": "QData"}[kind]


def generate_cpp_driver(
    top: str,
    seq: bool,
    clk: str | None,
    polarity: str | None,
    in_ports: list[dict[str, Any]],
    out_ports: list[dict[str, Any]],
    v_inputs: dict[str, dict[str, Any]],
    v_outputs: dict[str, dict[str, Any]],
    cycles: int,
    timing: str,
    stim_txt_path: pathlib.Path,
    out_txt_path: pathlib.Path,
) -> str:
    lines: list[str] = [
        "#include <cstdint>",
        "#include <cstdio>",
        "#include <cstdlib>",
        "#include <fstream>",
        "#include <iomanip>",
        "#include <iostream>",
        "#include <memory>",
        "#include <string>",
        '#include "verilated.h"',
        f'#include "V{top}.h"',
        "",
        "static uint64_t read_hex(std::ifstream& in) {",
        "    std::string tok;",
        "    if (!(in >> tok)) {",
        '        std::cerr << "Unexpected EOF reading stimulus\\n";',
        "        std::exit(2);",
        "    }",
        "    return std::stoull(tok, nullptr, 16);",
        "}",
        "",
        "static void read_wide_hex(std::ifstream& in, WData* words, int nwords, uint32_t top_mask) {",
        "    std::string tok;",
        "    if (!(in >> tok)) {",
        '        std::cerr << "Unexpected EOF reading wide stimulus\\n";',
        "        std::exit(2);",
        "    }",
        '    if (tok.size() >= 2 && tok[0] == \'0\' && (tok[1] == \'x\' || tok[1] == \'X\')) {',
        "        tok = tok.substr(2);",
        "    }",
        "    for (int i = 0; i < nwords; ++i) words[i] = 0;",
        "    int end = static_cast<int>(tok.size());",
        "    for (int k = 0; k < nwords && end > 0; ++k) {",
        "        int start = end > 8 ? end - 8 : 0;",
        "        words[k] = static_cast<WData>(std::stoul(tok.substr(start, end - start), nullptr, 16));",
        "        end = start;",
        "    }",
        "    words[nwords - 1] &= top_mask;",
        "}",
        "",
        "static void write_wide_hex(std::ofstream& out, const WData* words, int nwords, uint32_t top_mask) {",
        "    char prev_fill = out.fill('0');",
        '    out << "0x" << std::hex << (words[nwords - 1] & top_mask);',
        "    for (int k = nwords - 2; k >= 0; --k) {",
        "        out << std::setw(8) << std::setfill('0') << static_cast<uint32_t>(words[k]);",
        "    }",
        "    out.fill(prev_fill);",
        "}",
        "",
        "int main(int argc, char** argv) {",
        "    auto ctx = std::make_unique<VerilatedContext>();",
        "    ctx->commandArgs(argc, argv);",
        f"    auto top = std::make_unique<V{top}>(ctx.get());",
        f'    std::ifstream fin("{stim_txt_path}");',
        "    if (!fin) {",
        '        std::cerr << "Failed to open stimulus file\\n";',
        "        return 1;",
        "    }",
        f'    std::ofstream fout("{out_txt_path}");',
        "    if (!fout) {",
        '        std::cerr << "Failed to open output file\\n";',
        "        return 1;",
        "    }",
        "    int cycles = 0;",
        "    fin >> cycles;",
    ]

    if seq:
        if clk is None:
            raise ValueError(f"Sequential module {top} has no clock port")
        clk_inactive = 1 if polarity == "falling" else 0
        clk_active = 0 if polarity == "falling" else 1
        lines.append(f"    const uint8_t CLK_INACTIVE = {clk_inactive};")
        lines.append(f"    const uint8_t CLK_ACTIVE = {clk_active};")
        lines.append(f"    top->{cpp_ident(clk)} = CLK_INACTIVE;")

    lines.append("    for (int c = 0; c < cycles; ++c) {")

    for p in in_ports:
        pname = p["name"]
        vi = v_inputs[pname]
        if vi["kind"] == "W":
            if vi["array_len"] is not None:
                raise ValueError(f"Wide (>64b) array input not yet handled: {top}.{pname} ({vi['width']}b)")
            w = vi["width"]
            nwords = vi["words"]
            top_mask = "0xFFFFFFFFU" if (w % 32 == 0) else f"((1U << {w % 32}) - 1U)"
            lines.append(f"        read_wide_hex(fin, &top->{cpp_ident(pname)}[0], {nwords}, {top_mask});")
        elif vi["array_len"] is not None:
            arr_len = vi["array_len"]
            mask = cpp_mask(vi["width"])
            cty = cpp_type(vi["kind"])
            for idx in range(arr_len):
                lines.append(f"        top->{cpp_ident(pname)}[{idx}] = static_cast<{cty}>(read_hex(fin) & {mask});")
        else:
            mask = cpp_mask(vi["width"])
            cty = cpp_type(vi["kind"])
            lines.append(f"        top->{cpp_ident(pname)} = static_cast<{cty}>(read_hex(fin) & {mask});")

    def emit_sample() -> None:
        first = True
        for p in out_ports:
            pname = p["name"]
            vo = v_outputs[pname]
            if vo["kind"] == "W":
                if vo["array_len"] is not None:
                    raise ValueError(f"Wide (>64b) array output not yet handled: {top}.{pname} ({vo['width']}b)")
                w = vo["width"]
                nwords = vo["words"]
                top_mask = "0xFFFFFFFFU" if (w % 32 == 0) else f"((1U << {w % 32}) - 1U)"
                if not first:
                    lines.append('        fout << " ";')
                first = False
                lines.append(f"        write_wide_hex(fout, &top->{cpp_ident(pname)}[0], {nwords}, {top_mask});")
            elif vo["array_len"] is not None:
                mask = cpp_mask(vo["width"])
                for idx in range(vo["array_len"]):
                    sep = "" if first else ' << " "'
                    first = False
                    lines.append(f'        fout{sep} << "0x" << std::hex << (static_cast<uint64_t>(top->{cpp_ident(pname)}[{idx}]) & {mask});')
            else:
                mask = cpp_mask(vo["width"])
                sep = "" if first else ' << " "'
                first = False
                lines.append(f'        fout{sep} << "0x" << std::hex << (static_cast<uint64_t>(top->{cpp_ident(pname)}) & {mask});')
        lines.append('        fout << "\\n";')

    if not seq:
        lines.append("        top->eval();")
        emit_sample()
    elif timing == "pre-edge":
        lines.append(f"        top->{cpp_ident(clk)} = CLK_INACTIVE;")
        lines.append("        top->eval();")
        emit_sample()
        lines.append(f"        top->{cpp_ident(clk)} = CLK_ACTIVE;")
        lines.append("        top->eval();")
        lines.append(f"        top->{cpp_ident(clk)} = CLK_INACTIVE;")
        lines.append("        top->eval();")
    elif timing == "post-edge":
        lines.append(f"        top->{cpp_ident(clk)} = CLK_INACTIVE;")
        lines.append("        top->eval();")
        lines.append(f"        top->{cpp_ident(clk)} = CLK_ACTIVE;")
        lines.append("        top->eval();")
        lines.append(f"        top->{cpp_ident(clk)} = CLK_INACTIVE;")
        lines.append("        top->eval();")
        emit_sample()
    elif timing == "post-posedge-hold":
        lines.append(f"        top->{cpp_ident(clk)} = CLK_INACTIVE;")
        lines.append("        top->eval();")
        lines.append(f"        top->{cpp_ident(clk)} = CLK_ACTIVE;")
        lines.append("        top->eval();")
        emit_sample()
        lines.append(f"        top->{cpp_ident(clk)} = CLK_INACTIVE;")
        lines.append("        top->eval();")
    else:
        raise ValueError(f"Unknown timing mode: {timing!r}")

    lines.extend([
        "    }",
        "    top->final();",
        "    return 0;",
        "}",
        "",
    ])
    return "\n".join(lines)


def write_stim_txt(stim: dict[str, Any], path: pathlib.Path) -> None:
    ports = stim["ports"]
    rows = stim["inputs"]
    lines = [str(len(rows))]
    for row in rows:
        vals: list[str] = []
        for p in ports:
            v = row[p["name"]]
            if isinstance(v, list):
                vals.extend(v)
            else:
                vals.append(v)
        lines.append(" ".join(vals))
    path.write_text("\n".join(lines) + "\n")


def parse_out_txt(out_txt_path: pathlib.Path, out_ports: list[dict[str, Any]], expected_cycles: int) -> list[dict[str, Any]]:
    lines = [ln.strip() for ln in out_txt_path.read_text().splitlines() if ln.strip()]
    if len(lines) != expected_cycles:
        raise RuntimeError(f"Expected {expected_cycles} output lines, got {len(lines)}")
    outputs: list[dict[str, Any]] = []
    for ln in lines:
        toks = ln.split()
        pos = 0
        row: dict[str, Any] = {}
        for p in out_ports:
            pname = p["name"]
            w = p["width"]
            arr_len = p.get("array_len")
            if arr_len is not None:
                row[pname] = [fmt_hex(int(toks[pos + i], 16), w) for i in range(arr_len)]
                pos += arr_len
            else:
                row[pname] = fmt_hex(int(toks[pos], 16), w)
                pos += 1
        if pos != len(toks):
            raise RuntimeError(f"Output token count mismatch: consumed {pos}, got {len(toks)}")
        outputs.append(row)
    return outputs


def run_module_verilator(entry: dict[str, Any], timing: str, stim_dir: pathlib.Path, build_root: pathlib.Path, trace_dir: pathlib.Path) -> dict[str, Any]:
    cid = entry["id"]
    top = entry["top"]
    seq = bool(entry["sequential"])
    clk = entry.get("clock")
    polarity = entry.get("polarity")

    stim_path = stim_dir / f"{cid}.json"
    stim = json.loads(stim_path.read_text())
    mtrs_v = ROCQ_OUT_DIR / f"{pascal_module_name(cid)}.v"
    out_ports = parse_rocq_record(mtrs_v, "Outputs", "out_")

    mdir = build_root / cid
    mdir.mkdir(parents=True, exist_ok=True)
    eff_top = top
    sv_files = [str(SOURCES_DIR / f) for f in entry["files"]]
    sv_params = list(entry.get("parameters", []))
    # Work around Verilator 5.037 V3Param bug: passing --top-module on a recursive
    # module with -Gwidth_p=8 silently drops self-instantiations left/right (o=0).
    # Wrapping it with an instantiated #(.width_p(8)) keeps full recursive elaboration.
    if cid == "bsg_popcount":
        width_val = next((p["value"] for p in sv_params if p["name"] == "width_p"), "8")
        w_int = int(width_val)
        out_w = max(1, w_int.bit_length())
        wrap_path = mdir / "bsg_popcount_wrap.sv"
        wrap_path.write_text(
            f"module bsg_popcount_wrap (\n"
            f"  input  logic [{w_int - 1}:0] i,\n"
            f"  output logic [{out_w - 1}:0] o\n"
            f");\n"
            f"  bsg_popcount #(.width_p({w_int})) u_dut (.i(i), .o(o));\n"
            f"endmodule\n"
        )
        eff_top = "bsg_popcount_wrap"
        sv_files.append(str(wrap_path))
        sv_params = []

    base_cmd = [
        VERILATOR_BIN, "--cc", "--top-module", eff_top,
        "--Mdir", str(mdir),
        "--x-initial", "0", "--x-assign", "0",
        "--no-timing", "--no-assert-case", "-Wno-fatal",
    ]
    for inc in entry.get("include_dirs", []):
        base_cmd.append(f"-I{SOURCES_DIR / inc}")
    for d in entry.get("defines", []):
        base_cmd.append(f"-D{d}")
    for p in sv_params:
        base_cmd.append(f"-G{p['name']}={p['value']}")
    base_cmd.extend(sv_files)

    p1 = subprocess.run(base_cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=180)
    if p1.returncode != 0:
        raise RuntimeError(f"verilator --cc failed (rc={p1.returncode}): {(p1.stderr or p1.stdout)[:800]}")

    hdr = mdir / f"V{eff_top}.h"
    v_inputs, v_outputs = parse_verilator_ports(hdr)

    stim_in_ports = stim["ports"]
    expected_v_in = {p["name"] for p in stim_in_ports} | ({clk} if seq and clk else set())
    if set(v_inputs.keys()) != expected_v_in:
        raise RuntimeError(f"Input port mismatch for {cid}: verilator={sorted(v_inputs.keys())} expected={sorted(expected_v_in)}")
    expected_v_out = {p["name"] for p in out_ports}
    if set(v_outputs.keys()) != expected_v_out:
        raise RuntimeError(f"Output port mismatch for {cid}: verilator={sorted(v_outputs.keys())} expected={sorted(expected_v_out)}")

    for p in stim_in_ports:
        vi = v_inputs[p["name"]]
        if vi["width"] != p["width"] or vi["array_len"] != p.get("array_len"):
            raise RuntimeError(f"Input shape mismatch for {cid}.{p['name']}: verilator={vi} stim={p}")
    for p in out_ports:
        vo = v_outputs[p["name"]]
        if vo["width"] != p["width"] or vo["array_len"] != p.get("array_len"):
            raise RuntimeError(f"Output shape mismatch for {cid}.{p['name']}: verilator={vo} rocq={p}")

    stim_txt = mdir / "stim.txt"
    out_txt = mdir / "out.txt"
    write_stim_txt(stim, stim_txt)
    cpp_path = mdir / "sim_main.cpp"
    cpp_src = generate_cpp_driver(
        top=eff_top,
        seq=seq,
        clk=clk,
        polarity=polarity,
        in_ports=stim_in_ports,
        out_ports=out_ports,
        v_inputs=v_inputs,
        v_outputs=v_outputs,
        cycles=stim["cycles"],
        timing=timing,
        stim_txt_path=stim_txt,
        out_txt_path=out_txt,
    )
    cpp_path.write_text(cpp_src)

    exe_cmd = [
        *base_cmd,
        "--exe", str(cpp_path),
        "--build", "-j", "1",
        "-CFLAGS", "-O1",
    ]
    p2 = subprocess.run(exe_cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=240)
    if p2.returncode != 0:
        raise RuntimeError(f"verilator --build failed (rc={p2.returncode}): {(p2.stderr or p2.stdout)[:800]}")

    bin_path = mdir / f"V{eff_top}"
    if out_txt.exists():
        out_txt.unlink()
    p3 = subprocess.run([str(bin_path)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=60)
    if p3.returncode != 0:
        raise RuntimeError(f"V{eff_top} failed (rc={p3.returncode}): {(p3.stderr or p3.stdout)[:800]}")

    outputs = parse_out_txt(out_txt, out_ports, stim["cycles"])
    trace = {
        "id": cid,
        "simulator": "verilator",
        "timing": timing,
        "cycles": stim["cycles"],
        "outputs": outputs,
        "status": "ok",
        "error": None,
    }
    trace_dir.mkdir(parents=True, exist_ok=True)
    (trace_dir / f"{cid}.json").write_text(json.dumps(trace, indent=2) + "\n")
    return {"id": cid, "status": "ok", "simulator": "verilator", "cycles": stim["cycles"]}


def _worker(args_tuple: tuple[dict[str, Any], str, str, str, str]) -> dict[str, Any]:
    entry, timing, stim_dir, build_root, trace_dir = args_tuple
    cid = entry["id"]
    try:
        return run_module_verilator(
            entry,
            timing=timing,
            stim_dir=pathlib.Path(stim_dir),
            build_root=pathlib.Path(build_root),
            trace_dir=pathlib.Path(trace_dir),
        )
    except Exception as exc:
        err = f"{type(exc).__name__}: {exc}\n{traceback.format_exc()}"
        trace = {
            "id": cid,
            "simulator": "verilator",
            "timing": timing,
            "cycles": 0,
            "outputs": [],
            "status": "error",
            "error": err[:2000],
        }
        td = pathlib.Path(trace_dir)
        td.mkdir(parents=True, exist_ok=True)
        (td / f"{cid}.json").write_text(json.dumps(trace, indent=2) + "\n")
        return {"id": cid, "status": "error", "error": str(exc)[:300]}


def main() -> None:
    ap = argparse.ArgumentParser(description="Run Verilator differential simulation for benchmarks/manifest.json.")
    ap.add_argument("--timing", choices=("pre-edge", "post-edge", "post-posedge-hold"), default="pre-edge")
    ap.add_argument("--suite", choices=("all", "complete_designs", "misc"), default="all")
    ap.add_argument("--only", help="Comma-separated module IDs")
    ap.add_argument("--jobs", type=int, default=min(10, os.cpu_count() or 4))
    ap.add_argument("--stim-dir", type=pathlib.Path, default=STIMULI_DIR)
    ap.add_argument("--build-dir", type=pathlib.Path, default=BUILD_DIR)
    ap.add_argument("--trace-dir", type=pathlib.Path, default=TRACES_DIR)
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

    tasks = [(e, args.timing, str(args.stim_dir), str(args.build_dir), str(args.trace_dir)) for e in manifest]
    results: list[dict[str, Any]] = []
    if args.jobs <= 1:
        for t in tasks:
            r = _worker(t)
            results.append(r)
            print(f"[{r['status'].upper():5s}] {r['id']}", flush=True)
            if r["status"] != "ok":
                print(f"       {r.get('error','')}", flush=True)
    else:
        with concurrent.futures.ProcessPoolExecutor(max_workers=args.jobs) as pool:
            for r in pool.map(_worker, tasks):
                results.append(r)
                print(f"[{r['status'].upper():5s}] {r['id']}", flush=True)
                if r["status"] != "ok":
                    print(f"       {r.get('error','')}", flush=True)

    ok_n = sum(1 for r in results if r["status"] == "ok")
    print(f"\nRTL simulation ({args.timing}): {ok_n}/{len(results)} OK")
    if ok_n != len(results):
        sys.exit(1)


if __name__ == "__main__":
    main()
