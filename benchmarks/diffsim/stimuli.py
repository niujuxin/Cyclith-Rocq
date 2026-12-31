#!/usr/bin/env python3
"""Deterministic stimulus generator for multi-cycle differential simulation.

Generates benchmarks/diffsim/stimuli/<id>.json for all 40 benchmarks in
benchmarks/manifest.json. Port names and widths are extracted directly from
the certified Rocq *MTrs.v `Record Inputs` definitions so stimuli match both
Rocq and RTL exactly.
"""

from __future__ import annotations

import argparse
import json
import pathlib
import random
import re
import zlib
from typing import Any

BENCH_DIR = pathlib.Path(__file__).resolve().parent.parent
MANIFEST_PATH = BENCH_DIR / "manifest.json"
ROCQ_OUT_DIR = BENCH_DIR / "out"
DIFFSIM_DIR = pathlib.Path(__file__).resolve().parent
STIMULI_DIR = DIFFSIM_DIR / "stimuli"


def pascal_module_name(cid: str) -> str:
    parts = [p for p in re.split(r"[^A-Za-z0-9]+", cid) if p]
    name = "".join(p[:1].upper() + p[1:] for p in parts) + "MTrs"
    if not name or not name[0].isalpha():
        name = "B" + name
    return name


def parse_rocq_type(ty_str: str) -> dict[str, Any]:
    s = " ".join(ty_str.strip().split())
    m_bits = re.fullmatch(r"bits \(Z\.pos (\d+)%positive\)", s)
    if m_bits:
        return {"width": int(m_bits.group(1)), "array_len": None, "rocq_type": s}
    m_vec = re.fullmatch(r"Vector\.t \(bits \(Z\.pos (\d+)%positive\)\) (\d+)%nat", s)
    if m_vec:
        return {
            "width": int(m_vec.group(1)),
            "array_len": int(m_vec.group(2)),
            "rocq_type": s,
        }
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
        port_name = field_name[len(prefix):]
        info = parse_rocq_type(ty_str)
        entry: dict[str, Any] = {
            "name": port_name,
            "rocq_field": field_name,
            "width": info["width"],
        }
        if info["array_len"] is not None:
            entry["array_len"] = info["array_len"]
            entry["element_width"] = info["width"]
        ports.append(entry)
    return ports


def fmt_hex(value: int, width: int) -> str:
    mask = (1 << width) - 1
    hex_digits = (width + 3) // 4
    return f"0x{(value & mask):0{hex_digits}x}"


def random_port_value(rng: random.Random, width: int, cycle: int, *, pattern_idx: int | None) -> int:
    mask = (1 << width) - 1
    if pattern_idx == 0:
        return 0
    if pattern_idx == 1:
        return mask
    if pattern_idx == 2:
        pat = 0
        for b in range(width):
            if b % 2 == 0:
                pat |= 1 << b
        return pat & mask
    if pattern_idx == 3:
        pat = 0
        for b in range(width):
            if b % 2 == 1:
                pat |= 1 << b
        return pat & mask
    if pattern_idx == 4:
        return 1 << (width - 1)

    # Mostly uniform random, with ~10% boundary values.
    roll = rng.random()
    if roll < 0.03:
        return 0
    if roll < 0.06:
        return mask
    if roll < 0.08:
        return 1
    if roll < 0.10:
        return 1 << (width - 1)
    return rng.getrandbits(width) & mask


def rv32_r_type(funct7: int, rs2: int, rs1: int, funct3: int, rd: int, opcode: int = 0x33) -> int:
    return ((funct7 & 0x7F) << 25) | ((rs2 & 0x1F) << 20) | ((rs1 & 0x1F) << 15) | ((funct3 & 0x7) << 12) | ((rd & 0x1F) << 7) | (opcode & 0x7F)


def rv32_i_type(imm: int, rs1: int, funct3: int, rd: int, opcode: int = 0x13) -> int:
    return ((imm & 0xFFF) << 20) | ((rs1 & 0x1F) << 15) | ((funct3 & 0x7) << 12) | ((rd & 0x1F) << 7) | (opcode & 0x7F)


def rv32_s_type(imm: int, rs2: int, rs1: int, funct3: int, opcode: int = 0x23) -> int:
    imm12 = imm & 0xFFF
    return (((imm12 >> 5) & 0x7F) << 25) | ((rs2 & 0x1F) << 20) | ((rs1 & 0x1F) << 15) | ((funct3 & 0x7) << 12) | ((imm12 & 0x1F) << 7) | (opcode & 0x7F)


def rv32_u_type(imm20: int, rd: int, opcode: int = 0x37) -> int:
    return ((imm20 & 0xFFFFF) << 12) | ((rd & 0x1F) << 7) | (opcode & 0x7F)


def rv32_b_type(imm: int, rs2: int, rs1: int, funct3: int, opcode: int = 0x63) -> int:
    imm13 = imm & 0x1FFE
    b12 = (imm13 >> 12) & 1
    b10_5 = (imm13 >> 5) & 0x3F
    b4_1 = (imm13 >> 1) & 0xF
    b11 = (imm13 >> 11) & 1
    return (b12 << 31) | (b10_5 << 25) | ((rs2 & 0x1F) << 20) | ((rs1 & 0x1F) << 15) | ((funct3 & 0x7) << 12) | (b4_1 << 8) | (b11 << 7) | (opcode & 0x7F)


def _apply_protocol_enrichment(
    cid: str,
    cycles: int,
    reset_cycles: set[int],
    rng: random.Random,
    inputs: list[dict[str, Any]],
) -> None:
    """Enrich stimuli on selected modules for protocol activity and safe-cycle coverage."""
    if cid in ("p32_pcpi_div", "p32_pcpi_mul", "p32_pcpi_fast_mul"):
        is_div = cid == "p32_pcpi_div"
        is_fast_mul = cid == "p32_pcpi_fast_mul"
        funct3_choices = [4, 5, 6, 7] if is_div else [0, 1, 2, 3]
        txn_len = 40 if not is_fast_mul else 6
        edge_pairs = [
            (0x0000007B, 0x00000007),
            (0xFFFFFF85, 0x00000005),
            (0x0000002A, 0x00000000) if is_div else (0xFFFFFFFF, 0x00000003),
            (0x80000001, 0xFFFFFFFF),
            (0x12345678, 0x9ABCDEF0),
        ]
        c = 0
        txn_idx = 0
        while c < cycles:
            if c in reset_cycles:
                inputs[c]["pcpi_valid"] = fmt_hex(0, 1)
                c += 1
                continue
            # Leave a 1-cycle idle gap between transactions so PCPI cleanly restarts.
            funct3 = funct3_choices[txn_idx % len(funct3_choices)]
            insn = rv32_r_type(0x01, 2, 1, funct3, 3)
            if txn_idx < len(edge_pairs):
                rs1, rs2 = edge_pairs[txn_idx]
            else:
                rs1 = rng.getrandbits(32)
                rs2 = rng.getrandbits(32)
            txn_idx += 1
            for _ in range(txn_len):
                if c >= cycles or c in reset_cycles:
                    break
                inputs[c]["pcpi_valid"] = fmt_hex(1, 1)
                inputs[c]["pcpi_insn"] = fmt_hex(insn, 32)
                inputs[c]["pcpi_rs1"] = fmt_hex(rs1, 32)
                inputs[c]["pcpi_rs2"] = fmt_hex(rs2, 32)
                c += 1
            if c < cycles and c not in reset_cycles:
                inputs[c]["pcpi_valid"] = fmt_hex(0, 1)
                c += 1

    elif cid == "tg_registers":
        active_idx = 0
        for c in range(cycles):
            if c in reset_cycles:
                continue
            row = inputs[c]
            row["enable"] = fmt_hex(1, 1)
            if active_idx % 2 == 0:
                # UPDATE phase: write free registers R0..R12 across ARITH/MEM/CONST muxes.
                rd = (active_idx // 2) % 13
                mux = (active_idx // 2) % 3
                row["core_state"] = fmt_hex(0b110, 3)
                row["decoded_reg_write_enable"] = fmt_hex(1, 1)
                row["decoded_rd_address"] = fmt_hex(rd, 4)
                row["decoded_reg_input_mux"] = fmt_hex(mux, 2)
                row["alu_out"] = fmt_hex(rng.randrange(1, 256), 8)
                row["lsu_out"] = fmt_hex(rng.randrange(1, 256), 8)
                row["decoded_immediate"] = fmt_hex(rng.randrange(1, 256), 8)
            else:
                # REQUEST phase: read recently written registers + read-only R13..R15.
                prev_rd = ((active_idx - 1) // 2) % 13
                rs = prev_rd if rng.random() < 0.7 else rng.randrange(0, 16)
                rt = 13 + (active_idx % 3) if rng.random() < 0.35 else rng.randrange(0, 16)
                row["core_state"] = fmt_hex(0b011, 3)
                row["decoded_rs_address"] = fmt_hex(rs, 4)
                row["decoded_rt_address"] = fmt_hex(rt, 4)
            active_idx += 1

    elif cid == "tg_alu":
        active_idx = 0
        for c in range(cycles):
            if c in reset_cycles:
                continue
            row = inputs[c]
            # Drive EXECUTE frequently across ADD/SUB/MUL/DIV and NZP compare modes.
            if active_idx % 5 != 4:
                row["enable"] = fmt_hex(1, 1)
                row["core_state"] = fmt_hex(0b101, 3)
                row["decoded_alu_output_mux"] = fmt_hex(1 if active_idx % 5 == 3 else 0, 1)
                row["decoded_alu_arithmetic_mux"] = fmt_hex(active_idx % 4, 2)
            # Enforce legal non-zero divisor whenever DIV execute is selected.
            if (
                int(row["enable"], 16) == 1
                and int(row["core_state"], 16) == 0b101
                and int(row["decoded_alu_output_mux"], 16) == 0
                and int(row["decoded_alu_arithmetic_mux"], 16) == 3
                and int(row["rt"], 16) == 0
            ):
                row["rt"] = fmt_hex(rng.randrange(1, 256), 8)
            active_idx += 1

    elif cid == "p32_core":
        # Feed legal RV32IM instructions (aligned word/byte ops, no illegal opcodes/ECALL/EBREAK)
        # so picorv32 executes real ALU, load/store, branch, MUL, and DIV instructions without trapping.
        program = [
            rv32_i_type(17, 0, 0, 1),          # ADDI x1, x0, 17
            rv32_i_type(5, 0, 0, 2),           # ADDI x2, x0, 5
            rv32_r_type(0x00, 2, 1, 0, 3),     # ADD x3, x1, x2
            rv32_r_type(0x20, 2, 1, 0, 4),     # SUB x4, x1, x2
            rv32_s_type(0, 3, 0, 0),           # SB x3, 0(x0)  (always aligned)
            rv32_i_type(0, 0, 0, 5, 0x03),     # LB x5, 0(x0)  (always aligned)
            rv32_r_type(0x00, 2, 3, 4, 6),     # XOR x6, x3, x2
            rv32_r_type(0x01, 2, 1, 0, 7),     # MUL x7, x1, x2
            rv32_r_type(0x01, 2, 1, 4, 8),     # DIV x8, x1, x2
            rv32_u_type(0x12345, 9, 0x37),     # LUI x9, 0x12345
            rv32_b_type(4, 2, 1, 0),           # BEQ x1, x2, +4 (aligned)
            rv32_r_type(0x00, 3, 4, 6, 10),    # OR x10, x4, x3
            rv32_s_type(4, 7, 0, 2),           # SW x7, 4(x0)  (aligned word)
            rv32_i_type(4, 0, 2, 11, 0x03),    # LW x11, 4(x0) (aligned word)
        ]
        inst_idx = 0
        for c in range(cycles):
            if c in reset_cycles:
                inputs[c]["mem_ready"] = fmt_hex(0, 1)
                inputs[c]["mem_rdata"] = fmt_hex(0x00000013, 32)  # NOP
                inputs[c]["pcpi_wr"] = fmt_hex(0, 1)
                inputs[c]["pcpi_rd"] = fmt_hex(0, 32)
                inputs[c]["pcpi_wait"] = fmt_hex(0, 1)
                inputs[c]["pcpi_ready"] = fmt_hex(0, 1)
                inputs[c]["irq"] = fmt_hex(0, 32)
                continue
            row = inputs[c]
            ready = 1 if (c % 7 != 0) else 0
            if inst_idx < len(program):
                insn = program[inst_idx]
            else:
                kind = rng.randrange(0, 7)
                rd = rng.randrange(1, 16)
                rs1 = rng.randrange(0, 16)
                rs2 = rng.randrange(0, 16)
                if kind == 0:
                    insn = rv32_i_type(rng.randrange(-2048, 2048), rs1, rng.choice([0, 2, 3, 4, 6, 7]), rd)
                elif kind == 1:
                    f7 = 0x20 if rng.random() < 0.3 else 0x00
                    f3 = rng.choice([0, 5]) if f7 == 0x20 else rng.choice([0, 1, 2, 3, 4, 5, 6, 7])
                    insn = rv32_r_type(f7, rs2, rs1, f3, rd)
                elif kind == 2:
                    insn = rv32_r_type(0x01, rs2, rs1, rng.randrange(0, 8), rd)  # RV32M
                elif kind == 3:
                    insn = rv32_s_type(rng.randrange(0, 64), rs2, 0, 0)  # SB imm(x0)
                elif kind == 4:
                    insn = rv32_i_type(rng.randrange(0, 64), 0, 0, rd, 0x03)  # LB imm(x0)
                elif kind == 5:
                    insn = rv32_u_type(rng.getrandbits(20), rd, rng.choice([0x37, 0x17]))
                else:
                    insn = rv32_b_type(rng.choice([4, 8, 12]), rs2, rs1, rng.choice([0, 1, 4, 5, 6, 7]))
            if ready:
                inst_idx += 1
            row["mem_ready"] = fmt_hex(ready, 1)
            row["mem_rdata"] = fmt_hex(insn, 32)
            row["pcpi_wr"] = fmt_hex(0, 1)
            row["pcpi_rd"] = fmt_hex(0, 32)
            row["pcpi_wait"] = fmt_hex(0, 1)
            row["pcpi_ready"] = fmt_hex(0, 1)
            row["irq"] = fmt_hex(0 if rng.random() < 0.85 else (1 << rng.randrange(0, 4)), 32)

    elif cid == "ibex_alu":
        # Valid RV32I enum values from ibex_pkg::alu_op_e (RV32B = RV32BNone).
        rv32i_non_neg = [0, 2, 3, 4, 8, 9, 10]       # ADD, XOR, OR, AND, SRA, SRL, SLL
        rv32i_neg = [1, 23, 24, 25, 26, 27, 28, 40, 41]  # SUB, LT, LTU, GE, GEU, EQ, NE, SLT, SLTU
        all_rv32i_ops = rv32i_non_neg + rv32i_neg
        neg_set = set(rv32i_neg)
        for c in range(cycles):
            row = inputs[c]
            if c < 5:
                # Preserve corner-value operands while keeping legal op + mutually exclusive multdiv_sel_i.
                op = all_rv32i_ops[c % len(all_rv32i_ops)]
                row["operator_i"] = fmt_hex(op, 7)
                row["multdiv_sel_i"] = fmt_hex(0, 1)
            else:
                op = rng.choice(all_rv32i_ops)
                row["operator_i"] = fmt_hex(op, 7)
                if op in neg_set:
                    # ibex_alu.sv:91 unique case (1'b1) forbids multdiv_sel_i & adder_op_b_negate.
                    row["multdiv_sel_i"] = fmt_hex(0, 1)
                else:
                    row["multdiv_sel_i"] = fmt_hex(1 if rng.random() < 0.3 else 0, 1)


def generate_module_stimulus(entry: dict[str, Any], cycles: int, base_seed: int) -> dict[str, Any]:
    cid = entry["id"]
    mtrs_v = ROCQ_OUT_DIR / f"{pascal_module_name(cid)}.v"
    in_ports = parse_rocq_record(mtrs_v, "Inputs", "in_")

    seq = bool(entry["sequential"])
    clk = entry.get("clock")
    rst = entry.get("reset")
    rst_neg = bool(entry.get("reset_neg", False))
    polarity = entry.get("polarity")

    # Sanity check: clock port must not appear in Rocq Inputs for sequential modules.
    if seq and clk is not None:
        in_names = {p["name"] for p in in_ports}
        if clk in in_names:
            raise ValueError(f"{cid}: clock port {clk!r} unexpectedly present in Rocq Inputs")

    seed = (base_seed ^ zlib.crc32(cid.encode("utf-8"))) & 0xFFFFFFFF
    rng = random.Random(seed)

    # Define reset schedule for sequential modules that have a reset port.
    reset_cycles: set[int] = set()
    if seq and rst is not None:
        # Hold reset for initial cycles 0..3 and briefly mid-run at 50..51 (if within cycles).
        for c in range(min(4, cycles)):
            reset_cycles.add(c)
        if cycles >= 60:
            reset_cycles.add(50)
            reset_cycles.add(51)

    # First 5 non-reset cycles cover classic corner patterns (0, all-1, 0x55.., 0xAA.., MSB).
    pattern_map: dict[int, int] = {}
    pidx = 0
    for c in range(cycles):
        if c not in reset_cycles and pidx < 5:
            pattern_map[c] = pidx
            pidx += 1

    inputs: list[dict[str, Any]] = []
    for c in range(cycles):
        row: dict[str, Any] = {}
        in_reset = c in reset_cycles
        for p in in_ports:
            pname = p["name"]
            width = p["width"]
            array_len = p.get("array_len")
            if seq and rst is not None and pname == rst:
                val = (0 if rst_neg else 1) if in_reset else (1 if rst_neg else 0)
                row[pname] = fmt_hex(val, width)
            elif array_len is not None:
                pat = pattern_map.get(c)
                if c == 0 and in_reset:
                    vals = [0 for _ in range(array_len)]
                else:
                    vals = [
                        random_port_value(rng, width, c, pattern_idx=pat)
                        for _ in range(array_len)
                    ]
                row[pname] = [fmt_hex(v, width) for v in vals]
            else:
                if c == 0 and in_reset:
                    val = 0
                else:
                    val = random_port_value(rng, width, c, pattern_idx=pattern_map.get(c))
                row[pname] = fmt_hex(val, width)
        inputs.append(row)

    _apply_protocol_enrichment(cid, cycles, reset_cycles, rng, inputs)

    ports_meta = []
    for p in in_ports:
        pm: dict[str, Any] = {"name": p["name"], "width": p["width"]}
        if "array_len" in p:
            pm["array_len"] = p["array_len"]
            pm["element_width"] = p["element_width"]
        ports_meta.append(pm)

    return {
        "id": cid,
        "seed": seed,
        "sequential": seq,
        "clock": clk,
        "polarity": polarity,
        "reset": rst,
        "reset_neg": rst_neg,
        "cycles": cycles,
        "ports": ports_meta,
        "inputs": inputs,
    }


def main() -> None:
    ap = argparse.ArgumentParser(description="Generate deterministic stimuli for benchmarks/diffsim.")
    ap.add_argument("--cycles", type=int, default=100, help="Number of cycles per module (default: 100)")
    ap.add_argument("--seed", type=int, default=20261230, help="Base RNG seed")
    ap.add_argument("--suite", choices=("all", "complete_designs", "misc"), default="all")
    ap.add_argument("--only", help="Comma-separated module IDs")
    ap.add_argument("--out-dir", type=pathlib.Path, default=STIMULI_DIR)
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

    args.out_dir.mkdir(parents=True, exist_ok=True)
    for entry in manifest:
        stim = generate_module_stimulus(entry, args.cycles, args.seed)
        out_path = args.out_dir / f"{entry['id']}.json"
        out_path.write_text(json.dumps(stim, indent=2) + "\n")
    print(f"Generated {len(manifest)} stimulus files in {args.out_dir} (cycles={args.cycles}, base_seed={args.seed})")


if __name__ == "__main__":
    main()
