# Multi-Cycle Differential Simulation Summary

100-cycle differential simulation comparing certified Cyclith `MTrs` modules (executed inside the Rocq kernel via `vm_compute`) against Verilator (`--x-initial 0 --x-assign 0`, pre-edge output sampling).

- **Modules**: **75** (`PASS`: **69**, `PASS_FAIL_CLOSED_X`: **4**, `PASS_FAIL_CLOSED_UNDRIVEN`: **2**)
- **Cycles**: **7012/7500** `Done` (clean matched: **6900/6900**, mismatches: **0**)
- **Checks**: **51,400** port checks, **522,200** bit checks, **420/545** active output ports

- `PASS_FAIL_CLOSED_X`: module executes an upstream `'bx` literal or out-of-bounds array index, so Rocq's fail-closed semantics returns `Unsafe` instead of silently coercing X to 0.
- `PASS_FAIL_CLOSED_UNDRIVEN`: module depends on an upstream undriven `output reg` (`clint.raddr_o`), so Rocq's fail-closed semantics returns `Missing`.

## Complete Designs (53 Modules)

| ID | Variant | Repo | Kind | Verdict | Done | CleanMatch | Active Ports | Eval (s) |
|---|---|---|:---:|---|---:|---:|---:|---:|
| `tg_alu` | `raw` | `adam-maj/tiny-gpu` | SEQ | PASS | 100/100 | 100/100 | 1/1 | 0.54 |
| `tg_decoder` | `raw` | `adam-maj/tiny-gpu` | SEQ | PASS | 100/100 | 100/100 | 8/14 | 0.66 |
| `tg_lsu` | `raw` | `adam-maj/tiny-gpu` | SEQ | PASS | 100/100 | 100/100 | 7/7 | 0.61 |
| `tg_registers` | `raw` | `adam-maj/tiny-gpu` | SEQ | PASS | 100/100 | 100/100 | 2/2 | 0.96 |
| `tg_pc` | `raw` | `adam-maj/tiny-gpu` | SEQ | PASS | 100/100 | 100/100 | 1/1 | 0.57 |
| `tg_dispatch` | `raw` | `adam-maj/tiny-gpu` | SEQ | PASS | 100/100 | 100/100 | 4/5 | 1.65 |
| `tg_dcr__ieee_fixed` | `ieee_fixed` | `adam-maj/tiny-gpu` | SEQ | PASS | 100/100 | 100/100 | 1/1 | 0.48 |
| `tg_fetcher__ieee_fixed` | `ieee_fixed` | `adam-maj/tiny-gpu` | SEQ | PASS | 100/100 | 100/100 | 4/4 | 0.54 |
| `serv_aligner` | `raw` | `olofk/serv` | SEQ | PASS | 100/100 | 100/100 | 4/4 | 0.77 |
| `serv_alu` | `raw` | `olofk/serv` | SEQ | PASS | 100/100 | 100/100 | 2/2 | 0.91 |
| `serv_bufreg` | `raw` | `olofk/serv` | SEQ | PASS | 100/100 | 100/100 | 4/4 | 0.93 |
| `serv_bufreg2` | `raw` | `olofk/serv` | SEQ | PASS | 100/100 | 100/100 | 4/4 | 1.00 |
| `serv_compdec` | `raw` | `olofk/serv` | SEQ | PASS | 100/100 | 100/100 | 2/2 | 0.70 |
| `serv_csr` | `raw` | `olofk/serv` | SEQ | PASS | 100/100 | 100/100 | 3/3 | 0.99 |
| `serv_ctrl` | `raw` | `olofk/serv` | SEQ | PASS | 100/100 | 100/100 | 3/3 | 1.23 |
| `serv_decode` | `raw` | `olofk/serv` | SEQ | PASS | 100/100 | 100/100 | 41/44 | 4.03 |
| `serv_immdec` | `raw` | `olofk/serv` | SEQ | PASS | 100/100 | 100/100 | 5/5 | 0.64 |
| `serv_mem_if` | `raw` | `olofk/serv` | SEQ | PASS | 100/100 | 100/100 | 3/3 | 0.78 |
| `serv_rf_if` | `raw` | `olofk/serv` | COMB | PASS | 100/100 | 100/100 | 12/12 | 0.90 |
| `serv_rf_ram` | `raw` | `olofk/serv` | SEQ | PASS_FAIL_CLOSED_X | 27/100 | 0/0 | 1/1 | 9.85 |
| `serv_rf_ram_if` | `raw` | `olofk/serv` | SEQ | PASS | 100/100 | 100/100 | 8/8 | 1.02 |
| `serv_state` | `raw` | `olofk/serv` | SEQ | PASS | 100/100 | 100/100 | 21/23 | 1.52 |
| `serv_top` | `raw` | `olofk/serv` | SEQ | PASS | 100/100 | 100/100 | 19/21 | 75.35 |
| `serv_rf_top` | `raw` | `olofk/serv` | SEQ | PASS_FAIL_CLOSED_X | 0/100 | 0/0 | 0/11 | 107.78 |
| `serv_synth_wrapper` | `raw` | `olofk/serv` | SEQ | PASS | 100/100 | 100/100 | 10/11 | 95.21 |
| `tr_pc_reg` | `raw` | `liangkangnan/tinyriscv` | SEQ | PASS | 100/100 | 100/100 | 1/1 | 0.51 |
| `tr_ctrl` | `raw` | `liangkangnan/tinyriscv` | COMB | PASS | 100/100 | 100/100 | 3/3 | 0.59 |
| `tr_regs` | `raw` | `liangkangnan/tinyriscv` | SEQ | PASS | 100/100 | 100/100 | 3/3 | 3.04 |
| `tr_csr_reg` | `raw` | `liangkangnan/tinyriscv` | SEQ | PASS | 100/100 | 100/100 | 2/6 | 1.00 |
| `tr_if_id` | `raw` | `liangkangnan/tinyriscv` | SEQ | PASS | 100/100 | 100/100 | 3/3 | 0.97 |
| `tr_id` | `raw` | `liangkangnan/tinyriscv` | COMB | PASS | 100/100 | 100/100 | 12/16 | 1.40 |
| `tr_id_ex` | `raw` | `liangkangnan/tinyriscv` | SEQ | PASS | 100/100 | 100/100 | 13/13 | 4.43 |
| `tr_ex` | `raw` | `liangkangnan/tinyriscv` | COMB | PASS | 100/100 | 100/100 | 14/19 | 3.73 |
| `tr_div` | `raw` | `liangkangnan/tinyriscv` | SEQ | PASS | 100/100 | 100/100 | 4/4 | 1.09 |
| `tr_clint` | `raw` | `liangkangnan/tinyriscv` | SEQ | PASS_FAIL_CLOSED_UNDRIVEN | 0/100 | 0/0 | 0/7 | 1.15 |
| `tr_rib` | `raw` | `liangkangnan/tinyriscv` | COMB | PASS | 100/100 | 100/100 | 23/23 | 2.08 |
| `tr_tinyriscv` | `raw` | `liangkangnan/tinyriscv` | SEQ | PASS_FAIL_CLOSED_UNDRIVEN | 0/100 | 0/0 | 0/6 | 40.23 |
| `p32_regs` | `raw` | `YosysHQ/picorv32` | SEQ | PASS_FAIL_CLOSED_X | 85/100 | 0/0 | 2/2 | 2.69 |
| `p32_pcpi_mul` | `raw` | `YosysHQ/picorv32` | SEQ | PASS | 100/100 | 100/100 | 4/4 | 7.28 |
| `p32_pcpi_fast_mul` | `raw` | `YosysHQ/picorv32` | SEQ | PASS | 100/100 | 100/100 | 3/4 | 1.12 |
| `p32_pcpi_div` | `raw` | `YosysHQ/picorv32` | SEQ | PASS_FAIL_CLOSED_X | 0/100 | 0/0 | 0/4 | 0.65 |
| `p32_axi_adapter` | `raw` | `YosysHQ/picorv32` | SEQ | PASS | 100/100 | 100/100 | 12/13 | 1.12 |
| `p32_core__v4_adapted` | `v4_adapted` | `YosysHQ/picorv32` | SEQ | PASS | 100/100 | 100/100 | 8/18 | 21.82 |
| `p32_pcpi_div__v4_adapted` | `v4_adapted` | `YosysHQ/picorv32` | SEQ | PASS | 100/100 | 100/100 | 0/4 | 0.75 |
| `ddr3_ddr3_axi__ieee_fixed` | `ieee_fixed` | `ultraembedded/core_ddr3_controller` | SEQ | PASS | 100/100 | 100/100 | 6/24 | 52.90 |
| `ddr3_ddr3_axi_pmem__ieee_fixed` | `ieee_fixed` | `ultraembedded/core_ddr3_controller` | SEQ | PASS | 100/100 | 100/100 | 14/16 | 14.24 |
| `ddr3_ddr3_axi_pmem_fifo` | `raw` | `ultraembedded/core_ddr3_controller` | SEQ | PASS | 100/100 | 100/100 | 3/3 | 0.60 |
| `ddr3_ddr3_axi_retime` | `raw` | `ultraembedded/core_ddr3_controller` | SEQ | PASS | 100/100 | 100/100 | 27/27 | 4.81 |
| `ddr3_ddr3_axi_retime_fifo` | `raw` | `ultraembedded/core_ddr3_controller` | SEQ | PASS | 100/100 | 100/100 | 3/3 | 0.61 |
| `ddr3_ddr3_core` | `raw` | `ultraembedded/core_ddr3_controller` | SEQ | PASS | 100/100 | 100/100 | 5/19 | 8.53 |
| `ddr3_ddr3_fifo` | `raw` | `ultraembedded/core_ddr3_controller` | SEQ | PASS | 100/100 | 100/100 | 3/3 | 0.60 |
| `ddr3_ddr3_dfi_seq` | `raw` | `ultraembedded/core_ddr3_controller` | SEQ | PASS | 100/100 | 100/100 | 14/16 | 4.07 |
| `ddr3_ddr3_dfi_fifo` | `raw` | `ultraembedded/core_ddr3_controller` | SEQ | PASS | 100/100 | 100/100 | 3/3 | 1.26 |

## Misc Suite (22 Modules)

| ID | Variant | Repo | Kind | Verdict | Done | CleanMatch | Active Ports | Eval (s) |
|---|---|---|:---:|---|---:|---:|---:|---:|
| `ibex_alu` | `raw` | `lowRISC/ibex` | COMB | PASS | 100/100 | 100/100 | 5/5 | 45.67 |
| `ibex_branch_predict` | `raw` | `lowRISC/ibex` | COMB | PASS | 100/100 | 100/100 | 2/2 | 1.71 |
| `h3_frontend` | `scope_adapted` | `Wren6991/Hazard3` | SEQ | PASS | 100/100 | 100/100 | 14/29 | 20.60 |
| `h3_regfile_1w2r` | `raw` | `Wren6991/Hazard3` | SEQ | PASS | 100/100 | 100/100 | 2/2 | 3.14 |
| `h3_priority_encode` | `raw` | `Wren6991/Hazard3` | COMB | PASS | 100/100 | 100/100 | 1/1 | 6.06 |
| `h3_onehot_prio_dyn` | `raw` | `Wren6991/Hazard3` | COMB | PASS | 100/100 | 100/100 | 1/1 | 9.63 |
| `h3_shift_barrel` | `raw` | `Wren6991/Hazard3` | COMB | PASS | 100/100 | 100/100 | 1/1 | 8.73 |
| `cc_popcount` | `raw` | `pulp-platform/common_cells` | COMB | PASS | 100/100 | 100/100 | 1/1 | 0.82 |
| `cc_gray_to_binary` | `raw` | `pulp-platform/common_cells` | COMB | PASS | 100/100 | 100/100 | 1/1 | 0.70 |
| `pf_div` | `raw` | `projf/projf-explore` | SEQ | PASS | 100/100 | 100/100 | 5/6 | 0.79 |
| `pf_sqrt_int` | `raw` | `projf/projf-explore` | SEQ | PASS | 100/100 | 100/100 | 4/4 | 0.66 |
| `pf_mul` | `raw` | `projf/projf-explore` | SEQ | PASS | 100/100 | 100/100 | 5/5 | 0.60 |
| `bsg_fifo_shift_datapath` | `raw` | `bespoke-silicon-group/basejump_stl` | SEQ | PASS | 100/100 | 100/100 | 1/1 | 1.18 |
| `bsg_fifo_reorder` | `raw` | `bespoke-silicon-group/basejump_stl` | SEQ | PASS | 100/100 | 100/100 | 6/6 | 3.92 |
| `bsg_fifo_1r1w_small` | `raw` | `bespoke-silicon-group/basejump_stl` | SEQ | PASS | 100/100 | 100/100 | 3/3 | 3.36 |
| `bsg_arb_round_robin` | `raw` | `bespoke-silicon-group/basejump_stl` | SEQ | PASS | 100/100 | 100/100 | 1/1 | 4.08 |
| `bsg_sipo_full` | `raw` | `bespoke-silicon-group/basejump_stl` | SEQ | PASS | 100/100 | 100/100 | 3/3 | 6.76 |
| `bsg_crossbar_o_by_i` | `raw` | `bespoke-silicon-group/basejump_stl` | COMB | PASS | 100/100 | 100/100 | 1/1 | 18.99 |
| `bsg_popcount` | `raw` | `bespoke-silicon-group/basejump_stl` | COMB | PASS | 100/100 | 100/100 | 1/1 | 1.08 |
| `cvw_spi_fifo` | `raw` | `openhwfoundation/cvw` | SEQ | PASS | 100/100 | 100/100 | 4/5 | 0.72 |
| `cvw_tlblru` | `raw` | `openhwfoundation/cvw` | SEQ | PASS | 100/100 | 100/100 | 1/1 | 1.17 |
| `cvw_priorityaomux` | `raw` | `openhwfoundation/cvw` | COMB | PASS | 100/100 | 100/100 | 2/2 | 6.59 |
