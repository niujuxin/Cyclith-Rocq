# Formal Differential Simulation Contract (`benchmarks/diffsim/CONTRACT.md`)

This contract specifies the exact cycle semantics, initial state, port bit/element packing, and `Result` status rules required for sound multi-cycle differential simulation between certified Cyclith `MTrs` modules (`benchmarks/out/*MTrs.v`) and RTL simulation (Verilator) across all 40 benchmark modules in `benchmarks/manifest.json`.

Every rule below is derived directly from the formal definitions in `theories/Runtime/` and `theories/Activation/`.

---

## 1. Cycle Timing Contract (Pre-Edge Output Sampling)

### Formal Semantics
In `theories/Runtime/Cycle/IndexedCycle.v`, `runCompiledCycle` executes the precompiled cycle runner proved equivalent to `concreteMaskedCycleRun` (`indexedCycleRun_eq`, `checkedCompiledMTrs_certified`). In each cycle:
1. Combinational logic settles under bit/element-level masked Jacobi settling (`maskedSettle`) from `(current_flops s_t, current_inputs i_t)`.
2. `EdgePhase` (`theories/Runtime/Edge/EdgePhase.v`) extracts `outputs` from the settled combinational state **before** applying edge updates (`EdgePhase_outputs_settled`), and computes the register update `upd` committed via `trsT s_t upd`.

Therefore, for each cycle `t`:
- `runCompiledCycle compiled_cycle (encodeState i_t) s_t = Done (upd_t, outs_t)`.
- `outs_t` observes `(s_t, i_t)` **before** the clock edge commits `s_{t+1} = trsT s_t upd_t`.

### RTL Simulation Protocol
All 28 sequential modules in `benchmarks/manifest.json` use rising-edge clocks (`polarity = "rising"`). The remaining 12 modules are combinational (`sequential = false`, `clocks = []`).

#### Sequential Modules (28 modules)
1. **Initial state (before cycle `t = 0`)**:
   - All registers, flops, and memories initialized to `0` (`verilator --x-initial 0 --x-assign 0`).
   - Clock port initialized to `0`.
2. **For each cycle `t = 0, 1, ..., N-1`**:
   1. Drive all non-clock input ports with `inputs[t]` (masked to exact port width) while `clk = 0`.
   2. Settle combinational logic: `top->eval()`.
   3. **Sample all output ports now (pre-edge)** as `outputs[t]`.
   4. Rising edge: `clk = 1; top->eval()`.
   5. Return clock low: `clk = 0; top->eval()`.

> Sampling after step 4 (`clk = 1; eval()`) would observe `s_{t+1}` instead of `s_t` and shift every registered output by one cycle.

#### Combinational Modules (12 modules)
1. For each cycle `t = 0, 1, ..., N-1`: drive all ports in `Record Inputs` with `inputs[t]`, run `top->eval()`, and sample all output ports as `outputs[t]`.
   - Note: `ibex_branch_predict` has unused `clk_i` and `rst_ni` ports included in `Record Inputs` because `clocks = []`; they are driven as ordinary 1-bit data inputs.
2. In Rocq: evaluate `runCompiledCycle compiled_cycle (encodeState i_t) (encodeState zeroFlops)`.

---

## 2. Initial State (`zeroFlops`), Resets, and Mixed Comb/Edge Ownership

- Every module starts at `encodeState zeroFlops`, initializing all persistent registers and unpacked memory/regfile arrays to all-`0`.
- Mixed Comb/Edge lane ownership modules:
  - `bsg_fifo_shift_datapath`: `r[4]` is continuously assigned while `r[3:0]` are edge-driven.
  - `h3_frontend`: 6 unpacked FIFO arrays have disjoint mixed Comb/Edge lane ownership.
- Verilator is invoked with `--x-initial 0 --x-assign 0` so all flops and memory arrays start at `0`, matching `zeroFlops` (essential for the reset-less sequential modules `serv_alu`, `serv_bufreg`, `serv_decode`, `serv_immdec`, `pf_sqrt_int`, `bsg_fifo_shift_datapath`, and `h3_regfile_1w2r`).
- RTL compilation passes the exact `files`, `include_dirs`, `defines`, and `parameters` from `benchmarks/manifest.json` (e.g., `-DYOSYS -DBSG_HIDE_FROM_SYNTHESIS` for `basejump_stl`, `-DSYNTHESIS` for `ibex` and `cc_gray_to_binary`, `-GEXTENSION_C=0` for `h3_frontend`).
- For the 22 sequential modules with a reset port, `stimuli.py` asserts reset (respecting `reset_neg`) on cycles `0..3` and mid-run at cycles `50..51`.

---

## 3. Bit & Element Packing Order

Across all 40 generated `*MTrs.v` files:
- **All output ports** use `bits (Z.pos W)` via `bitsCodec W`.
- **All input ports except one** use `bits (Z.pos W)` via `bitsCodec W`.
- **One input port** uses `arrayCodec`: `cvw_priorityaomux` port `A : Vector.t (bits (Z.pos 32%positive)) 4%nat`.

### 3.1 Packed Bitvectors (`bits (Z.pos W)`)
- Bit `0` is the LSB (rightmost SV bit), encoded as unsigned hex `"0x..."` in `[0, 2^W - 1]`.
- Rocq conversion: `bits.of_Z (Z.pos W) z` and `Zmod.unsigned x`.
- Wide ports (`W > 32`) use 64-bit `uint64_t` / Verilator `QData`: `ibex_alu` (`multdiv_operand_a_i` 33b, `multdiv_operand_b_i` 33b, `adder_result_ext_o` 34b) and `p32_core` (`trace_data` 36b).
- Signed ports (`pf_div`, `pf_mul`) carry raw unsigned 2's-complement bit patterns masked to `W` bits.
- Non-zero right-bound packed ports (`serv_decode` `[31:2]`, `serv_immdec` `[31:7]`) align their rightmost SV bit to bit `0`.
- 2D packed arrays (`bsg_fifo_shift_datapath.sel_i`, `bsg_sipo_full.data_o`, `bsg_crossbar_o_by_i.{i,sel_oi_one_hot_i,o}`) pack element `0` at the LSB and element `N-1` at the MSB.

### 3.2 Unpacked Array Ordering (`cvw_priorityaomux.A`)
`cvw_priorityaomux` declares `input var logic [31:0] A [3:0]` with descending `DeclRange (3, 0)`.
- `Value.position (3, 0) i = 3 - i`, so Rocq `Vector` index `0` corresponds to SV `A[3]` and index `3` corresponds to SV `A[0]`.
- JSON `inputs[t]["A"]` stores `[A[0], A[1], A[2], A[3]]` in SV index order.
- `rocq_runner.py` inspects `DeclRange` in `*MTrs.v` and reverses descending lists when constructing `Vector.t`.
- Verilator's `top->A[k]` maps directly to SV `A[k]`.

---

## 4. `Result` Status Semantics and Comparison Policy

`runCompiledCycle` returns `Result (FlopsUpdate * OutputsState)` (`theories/Runtime/Core/Result.v`):
- `Done (upd, outs)`: combinational settling converged within `rounds`/`height`, all runtime safety checks passed, and `decodeOutputs outs = Some o`.
- `Missing | Exhausted | Unsafe | Invalid`: runtime absence, budget exhaustion, unsafe operation (e.g., division by zero or `unique case` violation), or malformed state.

`compare.py` checks:
- For **combinational** modules, every `Done` cycle must match Verilator bit-for-bit across all output ports.
- For **sequential** modules, `state_clean` starts `true` and becomes `false` after any non-`Done` cycle; every clean `Done` cycle must match Verilator bit-for-bit across all output ports.
- On the 40-module benchmark suite with protocol-valid stimuli on `p32_core`, `p32_pcpi_{div,mul,fast_mul}`, `tg_registers`, `tg_alu`, and `ibex_alu`, every cycle across all 40 modules is expected to return `Done` (`4,000 / 4,000`).

---

## 5. Verilator 5.037 Note for `bsg_popcount`

Invoking Verilator 5.037 directly with `--top-module bsg_popcount -Gwidth_p=8` on the recursive module `bsg_popcount` triggers a `V3Param` bug that drops the recursive `left`/`right` child instances (producing `o = 0`). `rtl_runner.py` wraps `bsg_popcount` in a thin pass-through SV module instantiating `bsg_popcount #(.width_p(8))` so full recursive elaboration occurs identically to Cyclith and Icarus Verilog.
