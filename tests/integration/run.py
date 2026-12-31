#!/usr/bin/env python3
"""End-to-end integration tests for Cyclith."""

import concurrent.futures
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
INTEGRATION = Path(__file__).resolve().parent
CORPUS = ROOT / "tests" / "corpus"
THEORIES = ROOT / "theories"
ROCQ = os.environ.get("ROCQ", "rocq")
ENV = {
    **os.environ,
    "PYTHONPATH": str(ROOT / "src"),
    "PYTHONDONTWRITEBYTECODE": "1",
    "ROCQ": ROCQ,
}
CLI = [sys.executable, "-B", "-m", "cyclith"]
CODEC = [sys.executable, "-B", "-m", "cyclith.codec"]

POSITIVE_CORPUS = [
    ("array_index", ["arrays_loops/arrays.sv"]),
    ("byte_ports", ["arrays_loops/byte_ports.sv"]),
    ("tiny_fifo", ["arrays_loops/fifo.sv"]),
    ("loop_nba", ["arrays_loops/loop_nba.sv"]),
    ("finite_loop", ["arrays_loops/loops.sv"]),
    ("tiny_memory", ["arrays_loops/memory.sv"]),
    ("nested_loops", ["arrays_loops/nested.sv"]),
    ("array_shapes", ["arrays_loops/shape.sv"]),
    ("indexed_slices", ["arrays_loops/slices.sv"]),
    ("whole_arrays", ["arrays_loops/whole.sv"]),
    ("captured_targets", ["assignments/capture.sv"]),
    ("nba_old", ["assignments/old_value.sv"]),
    ("nba_partial", ["assignments/partial.sv"]),
    ("static_casez", ["control/casez.sv"]),
    ("blocking_control", ["control/control.sv"]),
    ("comb_order", ["control/order.sv"]),
    ("comb_priority", ["control/priority.sv"]),
    ("comb_processes", ["control/processes.sv"]),
    ("context_width", ["expressions/context.sv"]),
    ("conversions", ["expressions/conversions.sv"]),
    ("divmod_small", ["expressions/divmod.sv"]),
    ("integral_values", ["expressions/integral.sv"]),
    ("integral_ops", ["expressions/operators.sv"]),
    ("integral_queries", ["expressions/queries.sv"]),
    ("signed_value", ["expressions/signed.sv"]),
    ("combined_core", ["types_packages/constants.sv", "hierarchy/composed.sv"]),
    ("value_parameters", ["hierarchy/configuration.sv"]),
    ("generated_lanes", ["hierarchy/generate.sv"]),
    ("generated_case", ["hierarchy/generate_case.sv"]),
    ("independent_instances", ["hierarchy/instances.sv"]),
    ("implicit_instances", ["hierarchy/instances.sv"]),
    ("aggregate_layout", ["types_packages/aggregate.sv"]),
    ("constant_function", ["types_packages/constant.sv"]),
    ("pure_function", ["types_packages/function.sv"]),
    ("package_user", ["types_packages/constants.sv", "types_packages/package_user.sv"]),
    ("typed_record", ["types_packages/record.sv"]),
]

ELAB_REJECTED = [
    ("implicit_net", "negative/implicit_net.sv"),
    ("casex_case", "negative/casex.sv"),
    ("localparam_override", "negative/localparam_override.sv"),
    ("missing_port", "negative/missing_port.sv"),
    ("missing_package", "negative/missing_package.sv"),
    ("duplicate_field", "negative/duplicate_field.sv"),
]

STATIC_REJECTED = [
    ("async_reset", "negative/async_reset.sv"),
    ("initial_case", "negative/initial.sv"),
    ("two_clocks", "negative/two_clocks.sv"),
]


def run_cmd(args, expect_ok=True):
    result = subprocess.run(
        [str(a) for a in args],
        env=ENV,
        capture_output=True,
        text=True,
    )
    ok = result.returncode == 0
    if ok != expect_ok:
        state = "succeed" if expect_ok else "fail"
        raise AssertionError(
            f"Expected command to {state} (exit {result.returncode}): "
            f"{[str(a) for a in args]}\nstdout:\n{result.stdout}\nstderr:\n{result.stderr}"
        )
    return result


def test_counter_e2e(tmp):
    counter_sv = INTEGRATION / "Counter.sv"
    mtrs_v = tmp / "CounterMTrs.v"
    ir_json = tmp / "Counter.json"
    meta_json = tmp / "Counter.meta.json"

    run_cmd([
        *CLI, "--top", "Counter", counter_sv,
        "--emit-mtrs", "--clock", "clk", "--reset", "rst_n", "--reset-neg",
        "--rounds", "16", "--height", "128", "--kernel-check",
        "-o", mtrs_v, "--emit-json", ir_json, "--emit-meta", meta_json,
    ])
    for artifact in (mtrs_v, ir_json, meta_json):
        assert artifact.is_file(), f"Missing output: {artifact}"

    # Determinism check and standalone codec equivalence.
    cert_v = tmp / "CounterCert.v"
    ir_json2 = tmp / "Counter2.json"
    run_cmd([
        *CLI, "--top", "Counter", counter_sv,
        "--certify", "-o", cert_v, "--emit-json", ir_json2,
    ])
    assert ir_json.read_bytes() == ir_json2.read_bytes(), "Non-deterministic IR JSON output"

    decoded_v = tmp / "CounterDecoded.v"
    run_cmd([*CODEC, ir_json, decoded_v, "--certify"])
    assert decoded_v.read_bytes() == cert_v.read_bytes(), "Codec output differs from CLI output"

    # Compile and kernel-check the emitted MTrs module with CounterVerify.v.
    verify_v = tmp / "CounterVerify.v"
    shutil.copyfile(INTEGRATION / "CounterVerify.v", verify_v)
    load = ["-Q", THEORIES, "Cyclith", "-Q", tmp, ""]
    run_cmd([ROCQ, "compile", *load, mtrs_v])
    compiled = run_cmd([ROCQ, "compile", *load, verify_v])
    closed = compiled.stdout.count("Closed under the global context")
    assert closed == 2, f"Expected 2 closed assumptions, got {closed}:\n{compiled.stdout}"
    run_cmd([
        ROCQ, "check", "-silent", "-bytecode-compiler", "yes",
        *load, "CounterMTrs", "CounterVerify",
    ])
    print("PASS counter end-to-end (MTrs emit, determinism, codec, CounterVerify)")
    return ir_json


def test_comb_and_params(tmp):
    xor_sv = tmp / "xor2.sv"
    xor_sv.write_text("module xor2(input logic a, b, output logic y); always_comb y = a ^ b; endmodule\n")
    run_cmd([*CLI, "--top", "xor2", xor_sv, "--emit-mtrs", "--kernel-check", "-o", tmp / "Xor2.v"])

    preg_sv = tmp / "preg.sv"
    preg_sv.write_text(
        "module preg #(parameter int W = 8)(input logic clk, input logic [W-1:0] d, output logic [W-1:0] q);\n"
        "  always_ff @(posedge clk) q <= d;\n"
        "endmodule\n"
    )
    preg_json = tmp / "preg.json"
    run_cmd([
        *CLI, "--top", "preg", "-PW=4", preg_sv,
        "--certify", "--kernel-check", "-o", tmp / "Preg.v", "--emit-json", preg_json,
    ])
    design = json.loads(preg_json.read_text())["design"]
    sym_d = next(s for s in design["symbol_table"].values() if s["symbol_name"] == "d")
    width = design["type_table"][sym_d["symbol_type"]]["type_desc"]["packed"]["packed_width"]
    assert width == 4, f"Expected parameter-overridden width 4 for d, got {width}"
    print("PASS combinational MTrs and parameter override")


def test_corpus(tmp):
    corpus_out = tmp / "corpus"
    corpus_out.mkdir()

    # Ensure every non-negative corpus .sv file is covered.
    all_positive_files = {
        str(p.relative_to(CORPUS))
        for p in CORPUS.rglob("*.sv")
        if "negative" not in p.relative_to(CORPUS).parts
    }
    covered_files = {rel for _, files in POSITIVE_CORPUS for rel in files}
    missing = sorted(all_positive_files - covered_files)
    assert not missing, f"Uncovered positive corpus files: {missing}"

    def import_positive(item):
        idx, (top, files) = item
        run_cmd([*CLI, "--top", top, *(CORPUS / f for f in files), "-o", corpus_out / f"P{idx}.v"])

    workers = min(4, os.cpu_count() or 1)
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        list(pool.map(import_positive, enumerate(POSITIVE_CORPUS)))

    for idx, (top, rel) in enumerate(ELAB_REJECTED):
        run_cmd([*CLI, "--top", top, CORPUS / rel, "-o", corpus_out / f"E{idx}.v"], expect_ok=False)

    for idx, (top, rel) in enumerate(STATIC_REJECTED):
        run_cmd([*CLI, "--top", top, CORPUS / rel, "--certify", "-o", corpus_out / f"S{idx}.v"], expect_ok=False)

    print(
        f"PASS corpus ({len(POSITIVE_CORPUS)} positive, "
        f"{len(ELAB_REJECTED)} elaboration-rejected, "
        f"{len(STATIC_REJECTED)} static-rejected)"
    )


def test_cli_rejections(tmp):
    counter_copy = tmp / "CounterCopy.sv"
    original = (INTEGRATION / "Counter.sv").read_bytes()
    counter_copy.write_bytes(original)
    rejected_out = tmp / "Rejected.v"

    cases = [
        ["--top", "Counter", counter_copy, "--emit-mtrs", "--clock", "absent", "-o", rejected_out],
        ["--top", "Counter", counter_copy, "--emit-mtrs", "--clock", "clk", "--reset", "absent", "-o", rejected_out],
        ["--top", "Counter", counter_copy, "--emit-mtrs", "--clock", "clk", "--reset-neg", "-o", rejected_out],
        ["--top", "Counter", counter_copy, "--certify", "-o", counter_copy],
    ]
    for args in cases:
        rejected_out.unlink(missing_ok=True)
        run_cmd([*CLI, *args], expect_ok=False)
        assert not rejected_out.exists(), f"Rejected run created output: {rejected_out}"
        assert counter_copy.read_bytes() == original, "Rejected run modified input source"
    print(f"PASS CLI rejections ({len(cases)} cases)")


def test_partial_write_e2e(tmp):
    arrays_sv = CORPUS / "arrays_loops" / "arrays.sv"
    mtrs_v = tmp / "ArrayIndexMTrs.v"
    run_cmd([
        *CLI, "--top", "array_index", arrays_sv,
        "--emit-mtrs", "--kernel-check", "-o", mtrs_v,
    ])
    verify_v = tmp / "ArrayIndexVerify.v"
    verify_v.write_text("""From Stdlib Require Import List ZArith.
Require Import ArrayIndexMTrs.
Import ListNotations.
Open Scope Z_scope.

Definition mkInput (a idx : Z) : ArrayIndexMTrs.Inputs :=
  {| in_a := bits.of_Z 4 a; in_index := bits.of_Z 1 idx |}.

Definition mkOutput (y : Z) : ArrayIndexMTrs.Outputs :=
  {| out_y := bits.of_Z 2 y |}.

Example array_index_reads :
  let inputs := map encodeState [mkInput 9 0; mkInput 9 1; mkInput 12 0; mkInput 12 1] in
  let '(_, outs) := mtrsRun ArrayIndexMTrs.mtrs inputs (encodeState ArrayIndexMTrs.zeroFlops) in
  map ArrayIndexMTrs.decodeOutputs outs =
    [Some (mkOutput 1); Some (mkOutput 2); Some (mkOutput 0); Some (mkOutput 3)].
Proof. vm_compute. reflexivity. Qed.

Print Assumptions array_index_reads.
""")
    load = ["-Q", THEORIES, "Cyclith", "-Q", tmp, ""]
    run_cmd([ROCQ, "compile", *load, mtrs_v])
    compiled = run_cmd([ROCQ, "compile", *load, verify_v])
    closed = compiled.stdout.count("Closed under the global context")
    assert closed == 1, f"Expected 1 closed assumption, got {closed}:\n{compiled.stdout}"
    run_cmd([
        ROCQ, "check", "-silent", "-bytecode-compiler", "yes",
        *load, "ArrayIndexMTrs", "ArrayIndexVerify",
    ])
    print("PASS partial-write masked settling end-to-end (array_index)")


def test_bounded_mixed_fifo_e2e(tmp):
    fifo_sv = INTEGRATION / "BoundedFifo.sv"
    mtrs_v = tmp / "BoundedFifoMTrs.v"
    run_cmd([
        *CLI, "--top", "BoundedFifo", fifo_sv,
        "--emit-mtrs", "--clock", "clk", "--reset", "rst_n", "--reset-neg",
        "--rounds", "16", "--height", "128", "--kernel-check", "-o", mtrs_v,
    ])
    verify_v = tmp / "BoundedFifoVerify.v"
    verify_v.write_text("""From Stdlib Require Import List Vector ZArith.
Require Import BoundedFifoMTrs.
Import ListNotations.
Open Scope Z_scope.

Definition mkIn (data : Z) (push pop : Z) : BoundedFifoMTrs.Inputs :=
  {| in_rst_n := bits.of_Z 1 1;
     in_mem_data := bits.of_Z 32 data;
     in_dbg_instr_data := bits.of_Z 32 0;
     in_mem_or_pmp_err := bits.of_Z 1 0;
     in_mem_break_any := bits.of_Z 2 0;
     in_mem_break_d_mode := bits.of_Z 2 0;
     in_mem_data_predbranch := bits.of_Z 2 0;
     in_mem_data_hwvld := bits.of_Z 2 3;
     in_fifo_pop := bits.of_Z 1 pop;
     in_fifo_push := bits.of_Z 1 push;
     in_fifo_dbg_inject := bits.of_Z 1 0;
     in_jump_now := bits.of_Z 1 0 |}.

Definition obs (o : option BoundedFifoMTrs.Outputs) :=
  match o with
  | Some r => Some (Vector.to_list (out_fifo_valid r), Vector.to_list (out_fifo_mem r))
  | None => None
  end.

Definition initialState :=
  buildReset mtrs_func BoundedFifoMTrs.pkg (encodeState (mkIn 0 0 0))
    (encodeState BoundedFifoMTrs.zeroFlops).

Definition b1 (x : Z) := bits.of_Z 1 x.
Definition b32 (x : Z) := bits.of_Z 32 x.

(* Push 17, push 34, pop (feeding 51 on the comb slot 2), then observe idle (68 on slot 2). *)
Example fifo_push_pop :
  let inputs := map encodeState [mkIn 17 1 0; mkIn 34 1 0; mkIn 51 0 1; mkIn 68 0 0] in
  let '(_, outs) := mtrsRun BoundedFifoMTrs.mtrs inputs initialState in
  map (fun o => obs (BoundedFifoMTrs.decodeOutputs o)) outs =
    [Some ([b1 0; b1 0; b1 0], [b32 0; b32 0; b32 17]);
     Some ([b1 1; b1 0; b1 0], [b32 17; b32 17; b32 34]);
     Some ([b1 1; b1 1; b1 0], [b32 17; b32 34; b32 51]);
     Some ([b1 1; b1 0; b1 0], [b32 34; b32 51; b32 68])].
Proof. vm_compute. reflexivity. Qed.

Print Assumptions fifo_push_pop.
""")
    load = ["-Q", THEORIES, "Cyclith", "-Q", tmp, ""]
    run_cmd([ROCQ, "compile", *load, mtrs_v])
    compiled = run_cmd([ROCQ, "compile", *load, verify_v])
    closed = compiled.stdout.count("Closed under the global context")
    assert closed == 1, f"Expected 1 closed assumption, got {closed}:\n{compiled.stdout}"
    run_cmd([
        ROCQ, "check", "-silent", "-bytecode-compiler", "yes",
        *load, "BoundedFifoMTrs", "BoundedFifoVerify",
    ])
    print("PASS bounded mixed-ownership FIFO end-to-end (BoundedFifo)")



def test_tier1_sv_features(tmp):
    tier1 = tmp / "tier1"
    tier1.mkdir()

    # 1. StringLiteral: integral literal passes with exact value; non-integral string rejected.
    str_sv = tier1 / "str_lit.sv"
    str_sv.write_text(
        "module str_lit(input logic en, output logic [15:0] y);\n"
        '  assign y = en ? "AB" : 16\'d0;\n'
        "endmodule\n"
    )
    str_mtrs = tier1 / "StrLitMTrs.v"
    run_cmd([*CLI, "--top", "str_lit", str_sv, "--emit-mtrs", "--kernel-check", "-o", str_mtrs])
    str_verify = tier1 / "StrLitVerify.v"
    str_verify.write_text("""From Stdlib Require Import List ZArith.
Require Import StrLitMTrs.
Import ListNotations.
Open Scope Z_scope.

Example str_lit_value :
  let '(_, outs) := mtrsRun StrLitMTrs.mtrs
    (map encodeState [{| in_en := bits.of_Z 1 1 |}; {| in_en := bits.of_Z 1 0 |}])
    (encodeState StrLitMTrs.zeroFlops) in
  map StrLitMTrs.decodeOutputs outs =
    [Some {| out_y := bits.of_Z 16 16706 |};
     Some {| out_y := bits.of_Z 16 0 |}].
Proof. vm_compute. reflexivity. Qed.

Print Assumptions str_lit_value.
""")
    load = ["-Q", THEORIES, "Cyclith", "-Q", tier1, ""]
    run_cmd([ROCQ, "compile", *load, str_mtrs])
    compiled = run_cmd([ROCQ, "compile", *load, str_verify])
    assert compiled.stdout.count("Closed under the global context") == 1, compiled.stdout
    run_cmd([ROCQ, "check", "-silent", "-bytecode-compiler", "yes", *load, "StrLitMTrs", "StrLitVerify"])

    str_bad = tier1 / "str_bad.sv"
    str_bad.write_text(
        "module str_bad(input logic a, output logic y);\n"
        '  localparam string S = "hi";\n'
        "  assign y = a;\n"
        "endmodule\n"
    )
    run_cmd([*CLI, "--top", "str_bad", str_bad, "-o", tier1 / "StrBad.v"], expect_ok=False)

    # 2. {0{...}} void replication in concatenation (literal & parameterized), plus empty concat reject.
    zrep_lit = tier1 / "zrep_lit.sv"
    zrep_lit.write_text(
        "module zrep_lit(input logic [3:0] a, b, output logic [3:0] y);\n"
        "  assign y = {{0{a}}, b};\n"
        "endmodule\n"
    )
    run_cmd([*CLI, "--top", "zrep_lit", zrep_lit, "--emit-mtrs", "--kernel-check", "-o", tier1 / "ZRepLit.v"])

    zrep_param = tier1 / "zrep_param.sv"
    zrep_param.write_text(
        "module zrep_param #(parameter int N = 0)(input logic [3:0] a, b, output logic [3:0] y);\n"
        "  assign y = {{N{a}}, b};\n"
        "endmodule\n"
    )
    run_cmd([*CLI, "--top", "zrep_param", zrep_param, "--emit-mtrs", "--kernel-check", "-o", tier1 / "ZRepParam.v"])

    zrep_empty = tier1 / "zrep_empty.sv"
    zrep_empty.write_text(
        "module zrep_empty(input logic [3:0] a, output logic [3:0] y);\n"
        "  assign y = {{0{a}}};\n"
        "endmodule\n"
    )
    run_cmd([*CLI, "--top", "zrep_empty", zrep_empty, "-o", tier1 / "ZRepEmpty.v"], expect_ok=False)

    # 3. --top-reachable-only SourceReview.
    unused_task = tier1 / "unused_task.sv"
    unused_task.write_text(
        "module unused_mod;\n"
        "  task automatic t; endtask\n"
        "endmodule\n"
        "module top_clean(input logic a, output logic y);\n"
        "  assign y = a;\n"
        "endmodule\n"
    )
    run_cmd([*CLI, "--top", "top_clean", unused_task, "--certify", "--kernel-check", "-o", tier1 / "TopClean.v"])

    unused_iface = tier1 / "unused_iface.sv"
    unused_iface.write_text(
        "interface unused_if; logic x; endinterface\n"
        "module top_clean(input logic a, output logic y); assign y = a; endmodule\n"
    )
    run_cmd([*CLI, "--top", "top_clean", unused_iface, "-o", tier1 / "UnusedIf.v"], expect_ok=False)

    unused_prog = tier1 / "unused_prog.sv"
    unused_prog.write_text(
        "program unused_p; endprogram\n"
        "module top_clean(input logic a, output logic y); assign y = a; endmodule\n"
    )
    run_cmd([*CLI, "--top", "top_clean", unused_prog, "-o", tier1 / "UnusedProg.v"], expect_ok=False)

    reach_task = tier1 / "reach_task.sv"
    reach_task.write_text(
        "module child_mod(input logic a, output logic y);\n"
        "  task automatic t; endtask\n"
        "  assign y = a;\n"
        "endmodule\n"
        "module top_parent(input logic a, output logic y);\n"
        "  child_mod u(.a(a), .y(y));\n"
        "endmodule\n"
    )
    run_cmd([*CLI, "--top", "top_parent", reach_task, "-o", tier1 / "ReachTask.v"], expect_ok=False)

    # 4. Static dead-branch initial pass; live/runtime initial reject.
    dead_init = tier1 / "dead_init.sv"
    dead_init.write_text(
        "module dead_init(input logic a, output logic y);\n"
        "  logic d;\n"
        "  assign y = a;\n"
        "  initial begin end\n"
        "  initial if (0) d = 1\'b0;\n"
        "endmodule\n"
    )
    run_cmd([*CLI, "--top", "dead_init", dead_init, "--certify", "--kernel-check", "-o", tier1 / "DeadInit.v"])

    live_init = tier1 / "live_init.sv"
    live_init.write_text(
        "module live_init(input logic a, output logic y);\n"
        "  logic d;\n"
        "  assign y = a;\n"
        "  initial d = 1\'b0;\n"
        "endmodule\n"
    )
    run_cmd([*CLI, "--top", "live_init", live_init, "--certify", "-o", tier1 / "LiveInit.v"], expect_ok=False)

    live_init_if1 = tier1 / "live_init_if1.sv"
    live_init_if1.write_text(
        "module live_init_if1(input logic a, output logic y);\n"
        "  logic d;\n"
        "  assign y = a;\n"
        "  initial if (1) d = 1\'b0;\n"
        "endmodule\n"
    )
    run_cmd([*CLI, "--top", "live_init_if1", live_init_if1, "--certify", "-o", tier1 / "LiveInitIf1.v"], expect_ok=False)

    print("PASS Tier-1 SV features (StringLiteral, {0{...}}, reachable SourceReview, dead initial)")


def test_audit_checks(tmp, counter_json):
    # 32-bit signed/unsigned integer bounds in schema.read_envelope.
    check_bounds = """
import copy, json, sys
from cyclith.schema import Rejected, read_envelope

base = json.loads(open(sys.argv[1]).read())

def find_node(obj, pred):
    if isinstance(obj, dict):
        if pred(obj):
            return obj
        for v in obj.values():
            hit = find_node(v, pred)
            if hit is not None:
                return hit
    elif isinstance(obj, list):
        for v in obj:
            hit = find_node(v, pred)
            if hit is not None:
                return hit
    return None

def check_case(name, mutate, expect_ok):
    env = copy.deepcopy(base)
    mutate(env["design"])
    try:
        read_envelope(env, compact_only=True)
        ok = True
    except Rejected:
        ok = False
    assert ok == expect_ok, f"{name}: expected ok={expect_ok}, got {ok}"

for val, ok in [(-2**31, True), (2**31 - 1, True), (-2**31 - 1, False), (2**31, False)]:
    def mut_z(d, v=val):
        n = find_node(d, lambda x: "range_left" in x)
        assert n is not None
        n["range_left"] = v
    check_case(f"Z={val}", mut_z, ok)

for val, ok in [(0, True), (2**31 - 1, True), (-1, False), (2**31, False)]:
    def mut_n(d, v=val):
        n = find_node(d, lambda x: "begin_byte" in x and "end_byte" in x)
        assert n is not None
        n["begin_byte"] = v
        n["end_byte"] = v
    check_case(f"N={val}", mut_n, ok)

for val, ok in [(1, True), (2**31 - 1, True), (0, False), (2**31, False)]:
    def mut_p(d, v=val):
        n = find_node(d, lambda x: "packed_width" in x)
        assert n is not None
        n["packed_width"] = v
    check_case(f"positive={val}", mut_p, ok)
"""
    run_cmd([sys.executable, "-B", "-c", check_bounds, counter_json])

    # Nested sibling `include resolution (inc/sub/outer.svh -> inc/sub/inner.svh).
    inc_dir = tmp / "inc_nested"
    sub_dir = inc_dir / "sub"
    sub_dir.mkdir(parents=True)
    (sub_dir / "inner.svh").write_text("`define SIBLING_W 4\n")
    (sub_dir / "outer.svh").write_text('`include "inner.svh"\n')
    top_sv = tmp / "top_inc.sv"
    top_sv.write_text(
        '`include "sub/outer.svh"\n'
        "module top_inc(input logic [`SIBLING_W-1:0] a, output logic [`SIBLING_W-1:0] y);\n"
        "  assign y = a;\n"
        "endmodule\n"
    )
    inc_json = tmp / "top_inc.json"
    inc_meta = tmp / "top_inc.meta.json"
    run_cmd([
        *CLI, "--top", "top_inc", "-I", inc_dir, top_sv,
        "--emit-mtrs", "--kernel-check", "-o", tmp / "TopInc.v",
        "--emit-json", inc_json, "--emit-meta", inc_meta,
    ])
    meta = json.loads(inc_meta.read_text())
    relpaths = [entry["relpath"] for entry in meta["includes"]]
    assert relpaths == ["sub/outer.svh", "sub/inner.svh"], f"Unexpected includes: {relpaths}"
    design = json.loads(inc_json.read_text())["design"]
    sym_a = next(s for s in design["symbol_table"].values() if s["symbol_name"] == "a")
    width = design["type_table"][sym_a["symbol_type"]]["type_desc"]["packed"]["packed_width"]
    assert width == 4, f"Expected sibling-included width 4, got {width}"

    # Opt-in CYCLITH_PROFILE=1 emits phase lines on stderr without breaking certification.
    prof_env = {**ENV, "CYCLITH_PROFILE": "1"}
    prof = subprocess.run(
        [str(a) for a in [*CLI, "--top", "top_inc", "-I", inc_dir, top_sv, "--certify", "-o", tmp / "TopIncProf.v"]],
        env=prof_env,
        capture_output=True,
        text=True,
    )
    assert prof.returncode == 0, prof.stderr
    assert "CYCLITH_PHASE elaboration " in prof.stderr, prof.stderr
    assert "CYCLITH_PHASE Certification " in prof.stderr, prof.stderr
    print("PASS audit checks (32-bit int bounds, nested sibling includes, CYCLITH_PROFILE=1)")

def main():
    with tempfile.TemporaryDirectory(prefix="cyclith-integration-") as directory:
        tmp = Path(directory)
        counter_json = test_counter_e2e(tmp)
        test_comb_and_params(tmp)
        test_partial_write_e2e(tmp)
        test_bounded_mixed_fifo_e2e(tmp)
        test_tier1_sv_features(tmp)
        test_audit_checks(tmp, counter_json)
        test_corpus(tmp)
        test_cli_rejections(tmp)
    print("PASS all integration tests")


if __name__ == "__main__":
    main()
