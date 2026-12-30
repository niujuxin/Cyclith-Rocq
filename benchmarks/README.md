# Cyclith Benchmark Suite

This directory contains a 40-module real-world SystemVerilog/Verilog benchmark suite drawn from 10 open-source hardware repositories, together with kernel-certification scripts, summary results, and a 100-cycle differential simulation harness comparing certified Cyclith `MTrs` modules against Verilator.

## Highlights

- **Kernel certification (`run_benchmarks.py`)**: **40/40 PASS** under `Cyclith --emit-mtrs --kernel-check` (`rocq check`), 28 sequential + 12 combinational, 13 multi-instance hierarchical designs (total wall time **221.0s** with `--jobs 4`; per-module median **18.37s**, max **63.41s**; peak RSS median **460 MB**, max **903 MB**).
- **Multi-cycle differential simulation (`diffsim/`)**: **40/40 PASS** against Verilator (`--x-initial 0 --x-assign 0`, pre-edge output sampling), **4,000/4,000** cycles `Done`, **26,600** port checks, **274,800** bit checks, **0 mismatches**, **228/266** active output ports.
- **Featured designs**: full RV32IM+IRQ CPU (`p32_core`), Hazard3 fetch frontend with mixed edge/combinational FIFO arrays (`h3_frontend`), untouched upstream mixed edge/combinational datapath (`bsg_fifo_shift_datapath`), recursive module instantiation (`bsg_popcount`), descending unpacked array port (`cvw_priorityaomux`), and wide (>32-bit) / 2D packed array ports (`ibex_alu`, `bsg_sipo_full`, `bsg_crossbar_o_by_i`).

## Source Repositories

| Repository | Commit | Modules |
|---|---|---:|
| `bespoke-silicon-group/basejump_stl` | `9b141608` | 7 |
| `Wren6991/Hazard3` | `8af99293` | 5 |
| `YosysHQ/picorv32` | `ef203c2b` | 5 |
| `liangkangnan/tinyriscv` | `7cb8c8aa` | 5 |
| `adam-maj/tiny-gpu` | `02b6c2ce` | 4 |
| `olofk/serv` | `f200eb2e` | 4 |
| `openhwfoundation/cvw` | `a203939b` | 3 |
| `projf/projf-explore` | `dd212c2e` | 3 |
| `lowRISC/ibex` | `35c95d7a` | 2 |
| `pulp-platform/common_cells` | `1adcbe93` | 2 |

Upstream `LICENSE` files are preserved under `sources/<repo>/` where provided by the upstream repository.

## Sanitization and Adaptations

`sanitize.py` strips only non-functional simulation/linter boilerplate (`` `timescale ``, `` `resetall ``, linter/pragma comments, assertion includes/statements, simulation-only checks, and non-`full_case`/`parallel_case` vendor attributes). Every staged file is SHA-256 pinned in `manifest.json`.

Three modules carry documented source adaptations for two-state synchronous semantics (noted per entry in `manifest.json`):
- `p32_core`: `ENABLE_FAST_MUL=ENABLE_DIV=ENABLE_IRQ=1`, 22 `'bx` literals replaced with `'b0`, `REGS_INIT_ZERO` moved to synchronous `!resetn`, unused `ENABLE_MUL` branch removed.
- `p32_pcpi_div`: 1 `'bx` literal on `pcpi_rd` replaced with `'b0`.
- `h3_frontend`: only the 9 `always @(posedge clk or negedge rst_n)` sensitivity lists converted to synchronous `always @(posedge clk)`.

All other 37 modules contain only untouched upstream RTL or `sanitize.py` boilerplate removal.

## Directory Layout

| Path | Description |
|---|---|
| `manifest.json` | Pinned metadata, compiler flags, parameters, clock/reset config, and SHA-256 hashes for all 40 modules |
| `sources/` | Staged SystemVerilog/Verilog source files and upstream licenses |
| `sanitize.py` | Non-functional boilerplate sanitizer used during staging |
| `run_benchmarks.py` | Parallel runner for `Cyclith --emit-mtrs --kernel-check` |
| `results.json` / `SUMMARY.md` | Machine-readable and markdown certification results |
| `diffsim/CONTRACT.md` | Formal pre-edge cycle timing, bit-packing, and `Result` status contract |
| `diffsim/stimuli.py` | Deterministic 100-cycle stimulus generator (`base_seed=20261230`) |
| `diffsim/rtl_runner.py` | Verilator simulation runner (pre-edge sampling, `--x-initial 0 --x-assign 0`) |
| `diffsim/rocq_runner.py` | Rocq kernel `vm_compute` runner executing `runCompiledCycle` on certified `*MTrs.v` |
| `diffsim/compare.py` | Bit-exact trace comparator |
| `diffsim/results.json` / `diffsim/SUMMARY.md` | Machine-readable and markdown differential simulation results |

Generated outputs (`out/`, `diffsim/vo/`, `diffsim/rtl_build/`, `diffsim/rocq_build/`, `diffsim/stimuli/`, `diffsim/rtl_traces/`, `diffsim/rocq_traces/`) are gitignored.

## Reproduction

Build Cyclith first (`make SLANG_PREFIX=...`), then run from the repository root (ensure `rocq` and `verilator` are on `PATH`, or override via `ROCQ` / `VERILATOR`):

```sh
# 1. Certify all 40 modules (--emit-mtrs --kernel-check)
python3 benchmarks/run_benchmarks.py --jobs 4 --timeout 600 --cpu-seconds 540 --memory-mb 6144

# 2. Generate deterministic 100-cycle stimuli
python3 benchmarks/diffsim/stimuli.py

# 3. Simulate RTL with Verilator (pre-edge sampling)
python3 benchmarks/diffsim/rtl_runner.py --jobs 10

# 4. Execute certified Rocq MTrs modules via kernel vm_compute
python3 benchmarks/diffsim/rocq_runner.py --jobs 8

# 5. Compare traces bit-for-bit
python3 benchmarks/diffsim/compare.py
```
