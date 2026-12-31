# Cyclith

Cyclith is an open-source tool that translates SystemVerilog designs into
certified, cycle-level transition systems in Rocq.

## Quickstart

Given a SystemVerilog module `Counter.sv`:

```systemverilog
module Counter (
  input  logic       clk,
  input  logic       rst_n,
  input  logic       enable,
  output logic [3:0] q
);
  logic [3:0] state;
  always_ff @(posedge clk) begin
    automatic logic [3:0] next;
    next = !rst_n ? 4'd0 : (enable ? state + 4'd1 : state);
    state <= next;
  end
  assign q = state;
endmodule
```

Elaborate, certify, and emit a kernel-checked native transition system:

```sh
PYTHONPATH=src python3 -m cyclith --top Counter Counter.sv \
  --emit-mtrs --clock clk --reset rst_n --reset-neg \
  --rounds 16 --height 128 \
  --kernel-check -o build/CounterMTrs.v
```

With `--clock clk --reset rst_n --reset-neg`, `clk` is excluded from `Inputs`
while `rst_n` remains a synchronous data input. You can then reason about
multi-cycle behavior directly in Rocq (`CounterProof.v`):

```coq
From Stdlib Require Import List ZArith.
Require Import CounterMTrs.
Import ListNotations.
Open Scope Z_scope.

Definition enabled : CounterMTrs.Inputs :=
  {| in_rst_n := bits.of_Z 1 1; in_enable := bits.of_Z 1 1 |}.
Definition hold : CounterMTrs.Inputs :=
  {| in_rst_n := bits.of_Z 1 1; in_enable := bits.of_Z 1 0 |}.

(* Drive the declared active-low reset from an arbitrary initial state. *)
Definition initialState :=
  buildReset mtrs_func CounterMTrs.pkg (encodeState enabled)
    (encodeState {| reg_state := bits.of_Z 4 7 |}).

Example counter_behavior :
  let inputs := map encodeState [enabled; hold; enabled] in
  let '(final, outs) := mtrsRun CounterMTrs.mtrs inputs initialState in
  map CounterMTrs.decodeOutputs outs =
    [Some {| out_q := bits.of_Z 4 0 |};
     Some {| out_q := bits.of_Z 4 1 |};
     Some {| out_q := bits.of_Z 4 1 |}] /\
  @decodeState CounterMTrs.Flops _ final = Some {| reg_state := bits.of_Z 4 2 |}.
Proof. vm_compute. split; reflexivity. Qed.

Print Assumptions counter_behavior.
(* Closed under the global context *)
```

Compile the proof against the generated module:

```sh
rocq compile -Q theories Cyclith -Q build "" CounterProof.v
```

## Prerequisites

External dependencies (not bundled):

- **Rocq** (`rocq` on `PATH`, or pass `ROCQ=/path/to/rocq`) with Stdlib
- **Slang** C++ library and headers (with `fmt`)
- **Python 3.10+**
- **C++20 compiler** and **GNU Make**

Tested environment: **Rocq 9.3** (Stdlib 9.2) and **Slang 9.1.0**.

## Build

A single `make` builds both the Rocq theories (`theories/`, 186 `.v` modules)
and the native elaborator (`build/slang-elaborator`, compiled with
`CXXFLAGS ?= -O2 -g0` by default):

```sh
make SLANG_PREFIX=/usr/local
```

If Slang is in an uninstalled source and build tree instead of a prefix:

```sh
make SLANG_SRC=/path/to/slang SLANG_BUILD=/path/to/slang/build
```

Optional overrides: `ROCQ=/path/to/rocq`, `CXX=g++`, `CXXFLAGS="-O2 -g0"`,
`JOBS=8`, `SLANG_CPPFLAGS`, `SLANG_LIBS`.
`src/cyclith/build_identity.py` records the compiler, flags, and Slang link
arguments used to build the elaborator in `build/identity.json`.

## CLI Reference

Invoke the Python package directly with `PYTHONPATH=src`.

Emit a kernel-checked `TypedDesign` and `StaticValid` certificate:

```sh
PYTHONPATH=src python3 -m cyclith --top Counter Counter.sv \
  --certify --kernel-check -o build/Counter.v
```

Emit a native transition-system module (`Inputs`, `Flops`, `Outputs`,
`runtime`, `design_index`, `compiled_cycle`, `mtrs`, `asChild`, and `pkg` when
`--reset` is given):

```sh
PYTHONPATH=src python3 -m cyclith --top Counter Counter.sv \
  --emit-mtrs --clock clk --reset rst_n --reset-neg \
  --rounds 16 --height 128 \
  --kernel-check -o build/CounterMTrs.v
```

Key options:

- `--manifest PATH` or `--top NAME FILE...` (mutually exclusive)
- `-P NAME=VALUE`: override top-level integral parameter (repeatable)
- `-D NAME[=VALUE]`: preprocessor macro definition (repeatable)
- `-I DIR` / `--incdir DIR`: include search directory (repeatable; resolves nested sibling includes)
- `-o PATH`: output Rocq file path (default: `Imported.v`)
- `--certify` / `--emit-mtrs`: emit `StaticValid` proof (and native `MTrs` interface)
- `--kernel-check`: run standalone `rocq check` before publishing outputs
- `--emit-json PATH` / `--emit-meta PATH`: write IR envelope and build metadata
- `--clock`, `--polarity {rising,falling}`, `--reset`, `--reset-neg`, `--rounds`, `--height`: options for `--emit-mtrs`
- `--max-nodes N`, `--cpu-seconds N`, `--timeout N`, `--memory-mb N`, `--rocq PATH`: resource budgets and Rocq executable override

Set `CYCLITH_PROFILE=1` in the environment to print opt-in per-phase timing and
peak-RSS diagnostics (`CYCLITH_PHASE ...`) on `stderr` during import and
certification.

Standalone JSON-IR-to-Rocq decoding is available via:

```sh
PYTHONPATH=src python3 -m cyclith.codec INPUT.json OUTPUT.v [--certify] [--rocq PATH] [--max-nodes N] [--cpu-seconds N] [--timeout N] [--memory-mb N]
```

## Verification and Audit

```sh
make test               # Build theories, elaborator, and 33 unit tests (219 .v total)
make audit              # Forbidden-escape scan + recursive `rocq check` (219 modules)
make verify             # Full audit + end-to-end and corpus integration tests
```

To run optional external Icarus Verilog smoke checks on the language-subset
corpus:

```sh
python3 -B tests/corpus/check.py
```

For real-world SystemVerilog benchmark provenance, certification results, and
Verilator differential simulation, see [`benchmarks/README.md`](benchmarks/README.md).

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
