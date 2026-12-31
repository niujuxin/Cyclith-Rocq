# Cyclith Benchmark Suite

This directory contains an 80-entry real-world SystemVerilog/Verilog benchmark suite organized into two tiers:

1. **`complete_designs`** (`sources/designs/`): exhaustive module coverage across **4 complete open-source hardware repositories** (**50 raw modules** plus **8 documented fix/adaptation variants**, **58 entries** total).
2. **`misc`** (`sources/misc/`): **22 standalone modules** drawn from **6 additional open-source hardware repositories** (retained from the earlier curated suite).

Together with kernel-certification scripts, summary results, and a 100-cycle differential simulation harness comparing certified Cyclith `MTrs` modules against Verilator, every source file is SHA-256 pinned in `manifest.json`.

## Highlights

- **Kernel certification (`run_benchmarks.py`)**: **66/66** expected-PASS entries certified under `Cyclith --emit-mtrs --kernel-check` (`rocq check`) and **80/80** matched expectation (`14/14` expected-FAIL entries fail cleanly with their recorded reason).
  - **`complete_designs`**: **40/50** raw modules PASS, **43/50** with documented IEEE-1800 fixes and two-state synchronous adaptations (**44/58** entries total, including `p32_pcpi_div__v4_adapted`).
  - **`misc`**: **22/22** modules PASS.
  - **Wall time & memory** (full 80-entry run with `--jobs 4`): **355.2s** total wall time; per-module median **18.26s** / max **65.12s**; peak RSS median **460 MB** / max **928 MB**.
- **Multi-cycle differential simulation (`diffsim/`)**: **66/66** certified modules verified across 100 cycles against Verilator (`--x-initial 0 --x-assign 0`, pre-edge output sampling):
  - Verdicts: **60 `PASS`**, **4 `PASS_FAIL_CLOSED_X`**, **2 `PASS_FAIL_CLOSED_UNDRIVEN`** (**0** mismatches).
  - **6,112/6,600** cycles `Done` (**6,000/6,000** clean matched), **40,000** port checks, **410,200** bit checks, **342/431** active output ports.
  - **Fail-closed semantics**:
    - `PASS_FAIL_CLOSED_X` (`serv_rf_ram`, `serv_rf_top`, `p32_regs`, `p32_pcpi_div`): upstream RTL executes an explicit `'bx` literal or out-of-bounds array index (`picorv32_regs` declares `regs [0:30]`), so Rocq's fail-closed `MTrs` returns `Unsafe` instead of silently coercing X to `0`. Their two-state synchronous variants (`p32_pcpi_div__v4_adapted`, `p32_core__v4_adapted`) run `100/100 Done` (`PASS`).
    - `PASS_FAIL_CLOSED_UNDRIVEN` (`tr_clint`, `tr_tinyriscv`): upstream `tinyriscv/core/clint.sv` declares `output reg [31:0] raddr_o` with no driver anywhere in the module, and `tinyriscv` wires it into `csr_reg`, so Rocq's fail-closed `MTrs` returns `Missing`.
  - **Unpacked array outputs**: `tg_dispatch` (`core_block_id [1:0]`, `core_thread_count [1:0]`) runs `100/100 Done` (`PASS`, `4/5` active ports).
  - **Deep combinational hierarchies**: `serv_top`, `serv_rf_top`, and `serv_synth_wrapper` use `"rounds": 32` in `manifest.json` so their 11–14 instance hierarchies settle completely (`serv_top` and `serv_synth_wrapper` run `100/100 Done` `PASS`; `serv_rf_top` returns `Unsafe` via `serv_rf_ram`'s `'bx`).

## Source Repositories

### Complete Designs (`sources/designs/`, 50 Raw Modules + 8 Variants)

| Repository | Commit | Raw (Pass / Total) | Variant | Variant (Pass / Total) |
|---|---|---:|---|---:|
| `adam-maj/tiny-gpu` | `02b6c2ce` | 6/12 | `ieee_fixed` (6 entries) | 8/12 |
| `olofk/serv` | `f200eb2e` | 17/18 | — | — |
| `liangkangnan/tinyriscv` | `7cb8c8aa` | 12/12 | — | — |
| `YosysHQ/picorv32` | `ef203c2b` | 5/8 | `v4_adapted` (2 entries) | 6/8 |
| **TOTAL** | — | **40/50** | — | **43/50** |

### Misc Suite (`sources/misc/`, 22 Modules — 22/22 PASS)

| Repository | Commit | Modules |
|---|---|---:|
| `bespoke-silicon-group/basejump_stl` | `9b141608` | 7 |
| `Wren6991/Hazard3` | `8af99293` | 5 |
| `openhwfoundation/cvw` | `a203939b` | 3 |
| `projf/projf-explore` | `dd212c2e` | 3 |
| `lowRISC/ibex` | `35c95d7a` | 2 |
| `pulp-platform/common_cells` | `1adcbe93` | 2 |

Upstream `LICENSE` files (and `picorv32/README.md`) are preserved alongside their staged sources where provided by the upstream repositories.

## Sanitization, Upstream Fixes, and Adaptations

- **Boilerplate sanitization (`sanitize.py`)**: strips only non-functional simulation/linter boilerplate (`` `timescale ``, `` `resetall ``, linter/pragma comments, assertion includes/statements, simulation-only checks, and non-`full_case`/`parallel_case` vendor attributes).
- **Upstream IEEE-1800 fixes (`patches/tiny_gpu.patch`)**: produces `sources/designs/tiny_gpu_fixed/` for the 6 `tiny-gpu` modules whose upstream files contain misplaced trailing commas in port/parameter/submodule lists or scalar `0` assigned to an unpacked array. With these fixes, `tg_dcr__ieee_fixed` and `tg_fetcher__ieee_fixed` pass certification (`8/12`).
- **Two-state synchronous adaptations**:
  - `sources/designs/picorv32_adapted/` (`p32_core__v4_adapted`, `p32_pcpi_div__v4_adapted`): replaces `'bx` literals with `'b0`, moves `REGS_INIT_ZERO` to synchronous `!resetn`, removes unused branches, and adapts `picorv32` outside the unsupported `TaskDeclaration` form.
  - `h3_frontend` (`scope_adapted`): converts the 9 `always @(posedge clk or negedge rst_n)` sensitivity lists to synchronous `always @(posedge clk)`.
- **Settling budget**: `serv_top`, `serv_rf_top`, and `serv_synth_wrapper` set `"rounds": 32` (default `16`) in `manifest.json` to match their hierarchical combinational settling depth.
- **Expected certification failures (14 entries in `complete_designs`)**:
  - `tiny-gpu` raw (6): upstream IEEE-1800 violations (fixed in `tiny_gpu_fixed/`).
  - `tiny-gpu` `ieee_fixed` (4: `scheduler`, `controller`, `core`, `gpu`): unsupported statement `Break`.
  - `serv_debug` (1): `SyncBoundaryError: DeclarationInitItem` (`DEBUG=1` only).
  - `picorv32` raw (3: `p32_core`, `p32_axi`, `p32_wb`): source form outside restricted profile (`TaskDeclaration`).

## Directory Layout

| Path | Description |
|---|---|
| `manifest.json` | Pinned metadata (`cyclith-benchmarks-2`), suite tags, compiler flags, parameters, clock/reset config, `rounds`, expected verdicts, fail-closed diffsim flags, and SHA-256 hashes for all 80 entries |
| `sources/designs/` | Complete-design sources (`tiny_gpu`, `tiny_gpu_fixed`, `serv`, `tinyriscv`, `picorv32`, `picorv32_adapted`) and upstream licenses |
| `sources/misc/` | 22 standalone modules across 6 repositories (`basejump_stl`, `common_cells`, `cvw`, `hazard3`, `ibex`, `projf_explore`) and upstream licenses |
| `patches/tiny_gpu.patch` | Unified diff from `sources/designs/tiny_gpu/` to `sources/designs/tiny_gpu_fixed/` |
| `sanitize.py` | Non-functional boilerplate sanitizer used during staging |
| `run_benchmarks.py` | Parallel runner for `Cyclith --emit-mtrs --kernel-check` (supports `--suite` and `--only`) |
| `results.json` / `SUMMARY.md` | Machine-readable and markdown certification results |
| `diffsim/CONTRACT.md` | Formal pre-edge cycle timing, bit-packing, and `Result` status contract |
| `diffsim/stimuli.py` | Deterministic 100-cycle stimulus generator (`base_seed=20261230`) |
| `diffsim/rtl_runner.py` | Verilator simulation runner (pre-edge sampling, `--x-initial 0 --x-assign 0`) |
| `diffsim/rocq_runner.py` | Rocq kernel `vm_compute` runner executing `runCompiledCycle` on certified `*MTrs.v` (scalar and unpacked-array ports) |
| `diffsim/compare.py` | Bit-exact trace comparator with strict fail-closed `Unsafe` / `Missing` verification |
| `diffsim/results.json` / `diffsim/SUMMARY.md` | Machine-readable and markdown differential simulation results |

Generated outputs (`out/`, `diffsim/vo/`, `diffsim/rtl_build/`, `diffsim/rocq_build/`, `diffsim/stimuli/`, `diffsim/rtl_traces/`, `diffsim/rocq_traces/`) are gitignored.

## Reproduction

Build Cyclith first (`make SLANG_PREFIX=...`), then run from the repository root (ensure `rocq` and `verilator` are on `PATH`, or override via `ROCQ` / `VERILATOR`):

```sh
# 1. Certify all 80 entries (--emit-mtrs --kernel-check)
python3 benchmarks/run_benchmarks.py --jobs 4 --timeout 600 --cpu-seconds 540 --memory-mb 6144
# Or run a single suite:
python3 benchmarks/run_benchmarks.py --suite complete_designs --jobs 4
python3 benchmarks/run_benchmarks.py --suite misc --jobs 4

# 2. Generate deterministic 100-cycle stimuli (66 expected-PASS entries)
python3 benchmarks/diffsim/stimuli.py

# 3. Simulate RTL with Verilator (pre-edge sampling)
python3 benchmarks/diffsim/rtl_runner.py --jobs 8

# 4. Execute certified Rocq MTrs modules via kernel vm_compute
python3 benchmarks/diffsim/rocq_runner.py --jobs 6

# 5. Compare traces bit-for-bit (writes diffsim/results.json and diffsim/SUMMARY.md)
python3 benchmarks/diffsim/compare.py
```

All `diffsim/*.py` scripts also accept `--suite complete_designs` / `--suite misc` and `--only id1,id2`.
