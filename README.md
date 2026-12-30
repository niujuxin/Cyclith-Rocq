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

## Supported SystemVerilog Subset

Cyclith targets synthesizable, synchronous, two-state RTL. Concrete positive
and negative examples live in [`tests/corpus/`](tests/corpus/) (48 files).

### Fundamental Design Assumptions

- **Single clock domain and polarity**: Every sequential process must trigger
  on a single `posedge` or `negedge` event of a scalar 1-bit clock routed from
  one top-level input port, with one consistent polarity across the design.
- **Synchronous reset**: Resets must be sampled synchronously as ordinary data
  inputs inside clocked processes; asynchronous reset sensitivity lists are
  rejected.
- **Two-state semantics**: Signals are modeled as two-state bit vectors
  (`0`/`1`); four-state `X`/`Z` propagation is not modeled (only `?`/`Z`
  don't-care masks in `casez` are accepted).
- **Latch-free, converging combinational logic**: Combinational blocks
  (`assign`, `always_comb`, `always @*`) must use blocking assignments only,
  infer no latches, and settle under bit/element-level masked Jacobi settling
  to a unique fixed point within the configured round budget.
- **Explicit initial state**: Power-up initialization (`initial` blocks and
  variable declaration initializers) is rejected; initial register states are
  supplied explicitly in Rocq (for example, via `buildReset`).
- **Single root and strict connectivity**: Designs must elaborate to a single
  top-level module with ANSI `input`/`output` ports, explicit net/variable
  declarations, and disjoint bit/element-level drivers (including disjoint
  same-symbol mixed edge/combinational ownership).

### Supported vs. Unsupported Constructs

| Category | Supported | Not Supported |
|---|---|---|
| **Clocking & Reset** | Single top-level scalar clock (`posedge` or `negedge`); synchronous reset sampled inside clocked logic | Multiple clocks, dual-edge triggers, `iff` event conditions, asynchronous resets (`always @(posedge clk or negedge rst)`), gated or computed clock expressions |
| **Processes & Assignments** | `assign`, `always_comb`, `always @*` / `always @(*)`, `always_ff`, single-edge `always @(posedge/negedge clk)`; blocking (`=`) and non-blocking (`<=`) assignments; partial/slice/indexed writes; disjoint same-symbol mixed edge/combinational drivers; compound blocking assignments | `initial` / `final` blocks, variable declaration initializers (`logic x = 0;`), inferred latches, non-blocking assignments in combinational processes or functions, compound NBA, `fork`/`join`, timed assignments (`#`, `@`) |
| **Data Types & Values** | Two-state scalars and vectors (`logic`, `bit`, `wire`, `byte`, `shortint`, `int`, `longint`, `integer`, `time`, signed/unsigned), packed arrays, fixed-size unpacked arrays, packed structs, enums, `typedef`, `parameter` / `localparam` | Four-state `X`/`Z` values, unpacked structs, unions, `real` / floating-point, `string`, dynamic or associative arrays, queues, classes, interfaces |
| **Control Flow & Subroutines** | `if`/`else`, `case`, `casez` (with `?`/`Z` masks), `unique`/`unique0`/`priority` qualifiers, bounded `for` / `foreach` / `repeat` loops with contextual bounded-loop footprint precision, combinational `automatic` functions (input arguments only) | `casex`, `casez` with `X` patterns, `while` / `do-while` / `forever` loops, tasks, functions with `output`/`ref` arguments or static local state |
| **Hierarchy & Ports** | Single top-level module, nested module instances, parameter overrides (`-P`), preprocessor macros and includes (`-D`, `-I`), `generate` (`if`/`for`/`case`), packages (`import`) | Multiple top-level roots, `inout` / `ref` / non-ANSI ports, implicit nets, `localparam` overrides, `defparam`, overlapping multi-driven bits/elements, drive strengths, gate primitives |
| **Timing & Simulation** | Whole-cycle semantics (bit/element-level masked Jacobi combinational settling + isolated edge execution), precompiled `CompiledCycle` indexed execution | Delays (`#`), full IEEE 1800-2023 delta-cycle event scheduling, SVA assertions, DPI/PLI, system tasks (`$display`, `$finish`) |

## Prerequisites

External dependencies (not bundled):

- **Rocq** (`rocq` on `PATH`, or pass `ROCQ=/path/to/rocq`) with Stdlib
- **Slang** C++ library and headers (with `fmt`)
- **Python 3.10+**
- **C++20 compiler** and **GNU Make**

Tested environment: **Rocq 9.3** (Stdlib 9.2) and **Slang 9.1.0**.

## Build

A single `make` builds both the Rocq theories (`theories/`, 180 `.v` modules)
and the native elaborator (`build/slang-elaborator`):

```sh
make SLANG_PREFIX=/usr/local
```

If Slang is in an uninstalled source and build tree instead of a prefix:

```sh
make SLANG_SRC=/path/to/slang SLANG_BUILD=/path/to/slang/build
```

Optional overrides: `ROCQ=/path/to/rocq`, `CXX=g++`, `CXXFLAGS="-O2"`,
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
- `-I DIR` / `--incdir DIR`: include search directory (repeatable)
- `--certify` / `--emit-mtrs`: emit `StaticValid` proof (and native `MTrs` interface)
- `--kernel-check`: run standalone `rocq check` before publishing outputs
- `--emit-json PATH` / `--emit-meta PATH`: write IR envelope and build metadata
- `--clock`, `--polarity {rising,falling}`, `--reset`, `--reset-neg`, `--rounds`, `--height`: options for `--emit-mtrs`

Standalone JSON-IR-to-Rocq decoding is available via:

```sh
PYTHONPATH=src python3 -m cyclith.codec INPUT.json OUTPUT.v [--certify]
```

## Verification and Audit

```sh
make test               # Build theories, elaborator, and 32 unit tests (212 .v total)
make audit              # Forbidden-escape scan + recursive `rocq check` (212 modules)
make verify             # Full audit + end-to-end and corpus integration tests
```

To run optional external Icarus Verilog smoke checks on the language-subset
corpus:

```sh
python3 -B tests/corpus/check.py
```

## Repository Layout and Key Theorems

| Path | Description |
|---|---|
| [`theories/`](theories/) | Rocq formalization and proofs (`IR/`, `Check/`, `Activation/`, `Runtime/`; 180 `.v`) |
| [`src/elaborator/`](src/elaborator/) | C++20 Slang AST elaborator and source review |
| [`src/schema/`](src/schema/) | IR constructor schema (`constructors.json`), generator, and C++ emitter |
| [`src/cyclith/`](src/cyclith/) | Python driver, codec, static certification, and native `MTrs` emitter |
| [`tests/unit/`](tests/unit/) | Rocq unit proof suites (32 `.v`) |
| [`tests/integration/`](tests/integration/) | End-to-end import, certification, `MTrs` verification, and corpus tests |
| [`tests/corpus/`](tests/corpus/) | 48 positive/negative SystemVerilog subset files + Icarus smoke checker |
| [`benchmarks/`](benchmarks/) | 40-module real-world SystemVerilog benchmark suite, certification runner, and multi-cycle differential simulation against Verilator |

See [`benchmarks/README.md`](benchmarks/README.md) for benchmark provenance,
certification results, and differential simulation reproduction instructions.

Selected entry-point theorems:

| Property | Theorem / Definition | File |
|---|---|---|
| Static checker soundness | `checkDesign_sound` | [`theories/Check/Check.v`](theories/Check/Check.v) |
| Masked combinational settling & capacity | `settleLoop_sound`, `settleCapacityFrom_sound` | [`theories/Runtime/Comb/Settling.v`](theories/Runtime/Comb/Settling.v), [`theories/Runtime/Comb/Capacity.v`](theories/Runtime/Comb/Capacity.v) |
| Edge-phase outputs & completeness | `EdgePhase_outputs_settled`, `EdgePhase_outputs_complete` | [`theories/Runtime/Edge/EdgePhase.v`](theories/Runtime/Edge/EdgePhase.v), [`theories/Runtime/Edge/Output.v`](theories/Runtime/Edge/Output.v) |
| Whole-cycle masked exactness & determinism | `concreteMaskedCycleRun_exact`, `concreteMaskedCycleRun_deterministic` | [`theories/Runtime/Cycle/MaskedMTrs.v`](theories/Runtime/Cycle/MaskedMTrs.v), [`theories/Runtime/Composition/FlatHeight.v`](theories/Runtime/Composition/FlatHeight.v) |
| Indexed & precompiled `CompiledCycle` execution | `indexedCycleRun_eq`, `checkedCompiledMTrs_certified` | [`theories/Runtime/Cycle/IndexedCycle.v`](theories/Runtime/Cycle/IndexedCycle.v) |
| Compositional black-box lifting | `blackbox_cycle`, `blackbox_trace` | [`theories/Runtime/Composition/Composition.v`](theories/Runtime/Composition/Composition.v) |

## Semantic and Trust Boundary

- **Proved in Rocq (axiom-free, `rocq check` verified)**: static checker
  soundness (`checkDesign_sound`), bit/element-level masked combinational
  settling and capacity soundness, edge-phase output settlement and
  completeness, whole-cycle masked exactness and determinism, bit-exact
  indexed and precompiled `CompiledCycle` execution (`checkedCompiledMTrs_certified`),
  and conditional compositional black-box replacement.
- **Outside the proof kernel (trusted)**: Slang parsing and elaboration,
  the C++20/Python transport layer (mitigated by schema hashing and
  kernel-checked `StaticValid`), placeholder `WFWidthPropagation` /
  `WFSignednessPropagation` predicates, and correspondence between the
  two-state single-clock cycle model and the full IEEE 1800-2023 event
  scheduler.
- **Certificate scope**: `StaticValid` certifies IR well-formedness, not
  convergence or design correctness. `MTrsOf` additionally requires decoded
  `Pre` coverage, `HonestImports`, and universal budget sufficiency
  (`ConcreteSufficient`).

## Future Work

- **Verified width and signedness propagation**: `WFWidthPropagation`,
  `WFSignednessPropagation`, and `checkPropagation` in
  [`theories/Check/Propagation.v`](theories/Check/Propagation.v) are currently
  placeholder `True` definitions, trusting Slang's IEEE 1800-2023 §§11.6–11.8
  context-determined width, signedness, and implicit-conversion elaboration.
  Implementing and verifying these checks in Rocq will move them inside the
  proof kernel.
- **Equivalence with IEEE 1800 event-driven scheduling**: Cyclith's cycle-level
  least-fixpoint execution model follows the approach of [*Revamping Verilog
  Semantics for Foundational Verification*](https://doi.org/10.1145/3763084)
  (Choi, Kim, and Kang, OOPSLA 2025),
  which proved equivalence with standard IEEE discrete-event scheduling for its
  subset. While Cyclith mechanizes the cycle-level semantics and bit-exact
  indexed engine in Rocq, migrating and extending that scheduling-equivalence
  proof to Cyclith's SystemVerilog IR and runtime (including mixed blocking and
  non-blocking assignments in `always_ff`) has not yet been completed.
- **Broader SystemVerilog coverage**: Extending support beyond single-clock,
  synchronous-reset, two-state RTL (such as asynchronous resets, multiple clock
  domains, and additional constructs listed as unsupported above).
- **Scalability and proof automation**: Scaling reasoning on larger RTL designs
  beyond direct `vm_compute` evaluation and automating compositional
  verification workflows built on the black-box replacement theorems.

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
