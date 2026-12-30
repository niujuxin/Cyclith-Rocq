# Multi-Cycle Differential Simulation Summary

Cross-check of all **40** kernel-certified Cyclith `MTrs` modules (`runCompiledCycle` executed inside the Rocq kernel via `Eval vm_compute`) against Verilator RTL simulation (`--x-initial 0 --x-assign 0`, pre-edge output sampling per [`CONTRACT.md`](CONTRACT.md)).

## Headline Results

- **Verdict**: **40 / 40 PASS** (28 sequential + 12 combinational)
- **Cycles evaluated**: **4,000** (`100` cycles per module, base seed `20261230`)
- **`Done` convergence**: **4,000 / 4,000** (`100.0%`, 0 `Missing`/`Exhausted`/`Unsafe`/`Invalid`)
- **Exact bit-for-bit matches**: **4,000 / 4,000** cycles (**26,600** port checks, **274,800** bit checks, **0 mismatches**)
- **Dynamic output activity**: **228 / 266** output ports toggling dynamically across all 40/40 modules
- **Rocq `vm_compute` evaluation time (100 cycles/module)**: median **1.63s**, max **40.20s** (`ibex_alu`); `.vo` compile max **35.87s** (`ibex_alu`)

## Per-Module Results

| # | ID | Kind | Verdict | Done | Matched | Unique Vecs | Active Ports | Bits/Cyc | `.vo` (s) | Eval (s) |
|---:|---|:---:|:---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | `tg_alu` | SEQ | PASS | 100/100 | 100/100 | 40 | 1/1 | 8 | 0.55 | 0.69 |
| 2 | `tg_decoder` | SEQ | PASS | 100/100 | 100/100 | 8 | 8/14 | 34 | 0.84 | 1.08 |
| 3 | `tg_lsu` | SEQ | PASS | 100/100 | 100/100 | 4 | 7/7 | 36 | 0.69 | 0.97 |
| 4 | `tg_registers` | SEQ | PASS | 100/100 | 100/100 | 44 | 2/2 | 16 | 0.71 | 1.43 |
| 5 | `p32_core` | SEQ | PASS | 100/100 | 100/100 | 88 | 13/18 | 307 | 11.79 | 25.96 |
| 6 | `p32_pcpi_div` | SEQ | PASS | 100/100 | 100/100 | 4 | 4/4 | 35 | 0.77 | 1.29 |
| 7 | `p32_pcpi_mul` | SEQ | PASS | 100/100 | 100/100 | 5 | 4/4 | 35 | 0.94 | 6.46 |
| 8 | `p32_pcpi_fast_mul` | SEQ | PASS | 100/100 | 100/100 | 39 | 3/4 | 35 | 0.77 | 2.03 |
| 9 | `p32_axi_adapter` | SEQ | PASS | 100/100 | 100/100 | 99 | 12/13 | 144 | 0.80 | 1.42 |
| 10 | `ibex_alu` | COMB | PASS | 100/100 | 100/100 | 100 | 5/5 | 100 | 35.87 | 40.20 |
| 11 | `ibex_branch_predict` | COMB | PASS | 100/100 | 100/100 | 99 | 2/2 | 33 | 33.69 | 1.62 |
| 12 | `serv_alu` | SEQ | PASS | 100/100 | 100/100 | 4 | 2/2 | 2 | 0.64 | 1.21 |
| 13 | `serv_bufreg` | SEQ | PASS | 100/100 | 100/100 | 74 | 4/4 | 67 | 0.66 | 1.39 |
| 14 | `serv_decode` | SEQ | PASS | 100/100 | 100/100 | 45 | 41/44 | 57 | 1.66 | 4.57 |
| 15 | `serv_immdec` | SEQ | PASS | 100/100 | 100/100 | 74 | 5/5 | 17 | 0.64 | 1.06 |
| 16 | `tr_div` | SEQ | PASS | 100/100 | 100/100 | 31 | 4/4 | 39 | 0.98 | 1.30 |
| 17 | `tr_id_ex` | SEQ | PASS | 100/100 | 100/100 | 41 | 13/13 | 327 | 1.94 | 6.08 |
| 18 | `tr_if_id` | SEQ | PASS | 100/100 | 100/100 | 31 | 3/3 | 72 | 0.75 | 1.43 |
| 19 | `tr_ex` | COMB | PASS | 100/100 | 100/100 | 100 | 14/19 | 308 | 3.59 | 3.69 |
| 20 | `tr_rib` | COMB | PASS | 100/100 | 100/100 | 39 | 23/23 | 519 | 1.34 | 2.20 |
| 21 | `h3_frontend` | SEQ | PASS | 100/100 | 100/100 | 99 | 14/29 | 234 | 2.89 | 17.98 |
| 22 | `h3_regfile_1w2r` | SEQ | PASS | 100/100 | 100/100 | 54 | 2/2 | 64 | 0.79 | 3.24 |
| 23 | `h3_priority_encode` | COMB | PASS | 100/100 | 100/100 | 7 | 1/1 | 4 | 0.74 | 5.66 |
| 24 | `h3_onehot_prio_dyn` | COMB | PASS | 100/100 | 100/100 | 9 | 1/1 | 8 | 0.81 | 10.05 |
| 25 | `h3_shift_barrel` | COMB | PASS | 100/100 | 100/100 | 89 | 1/1 | 32 | 1.18 | 9.34 |
| 26 | `cc_popcount` | COMB | PASS | 100/100 | 100/100 | 12 | 1/1 | 5 | 0.50 | 0.81 |
| 27 | `cc_gray_to_binary` | COMB | PASS | 100/100 | 100/100 | 76 | 1/1 | 8 | 0.51 | 0.67 |
| 28 | `pf_div` | SEQ | PASS | 100/100 | 100/100 | 15 | 5/6 | 13 | 0.89 | 1.29 |
| 29 | `pf_sqrt_int` | SEQ | PASS | 100/100 | 100/100 | 12 | 4/4 | 18 | 0.66 | 1.04 |
| 30 | `pf_mul` | SEQ | PASS | 100/100 | 100/100 | 45 | 5/5 | 12 | 0.79 | 0.99 |
| 31 | `bsg_fifo_shift_datapath` | SEQ | PASS | 100/100 | 100/100 | 29 | 1/1 | 8 | 0.67 | 1.63 |
| 32 | `bsg_fifo_reorder` | SEQ | PASS | 100/100 | 100/100 | 67 | 6/6 | 15 | 1.45 | 4.97 |
| 33 | `bsg_fifo_1r1w_small` | SEQ | PASS | 100/100 | 100/100 | 50 | 3/3 | 10 | 1.25 | 4.14 |
| 34 | `bsg_arb_round_robin` | SEQ | PASS | 100/100 | 100/100 | 5 | 1/1 | 4 | 0.84 | 4.76 |
| 35 | `bsg_sipo_full` | SEQ | PASS | 100/100 | 100/100 | 60 | 3/3 | 34 | 2.19 | 9.08 |
| 36 | `bsg_crossbar_o_by_i` | COMB | PASS | 100/100 | 100/100 | 93 | 1/1 | 32 | 3.85 | 20.16 |
| 37 | `bsg_popcount` | COMB | PASS | 100/100 | 100/100 | 9 | 1/1 | 4 | 0.66 | 1.25 |
| 38 | `cvw_spi_fifo` | SEQ | PASS | 100/100 | 100/100 | 47 | 4/5 | 12 | 0.63 | 1.15 |
| 39 | `cvw_tlblru` | SEQ | PASS | 100/100 | 100/100 | 5 | 1/1 | 4 | 0.69 | 1.45 |
| 40 | `cvw_priorityaomux` | COMB | PASS | 100/100 | 100/100 | 85 | 2/2 | 36 | 0.65 | 7.27 |

## Notes

- Every module executes the same generated Rocq driver calling `runCompiledCycle <Mod>.compiled_cycle (encodeState di) s` starting from `encodeState <Mod>.zeroFlops`, with no bypasses or Python reimplementation.
- `cvw_priorityaomux` port `A` (`logic [31:0] A [3:0]`, descending `DeclRange (3, 0)`) reverses JSON SV-order elements when building Rocq `Vector.t` per [`CONTRACT.md`](CONTRACT.md).
- `bsg_popcount` uses a thin pass-through SV wrapper in `rtl_runner.py` to avoid a Verilator 5.037 `V3Param` bug that drops recursive self-instantiations when `--top-module` overrides `width_p` directly.
- Protocol-valid stimuli exercise multi-cycle RV32M transactions on `p32_pcpi_{div,mul,fast_mul}`, register read/write sequences on `tg_registers`, non-zero-divisor ALU execution on `tg_alu`, trap-free RV32IM execution on `p32_core`, and legal `alu_op_e` encodings on `ibex_alu`.
