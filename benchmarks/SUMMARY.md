# Cyclith Benchmark Suite — Certification Summary

Command: `Cyclith --emit-mtrs --kernel-check` | Total: **40** (28 seq / 12 comb, 13 multi-instance) | Kernel-Certified PASS: **40/40**

Certification time (per module): median **18.37s**, max **63.41s** | Peak RSS: median **460 MB**, max **903 MB**

| # | ID | Repo (Stars) | Category | Seq | Code LoC | Inst (Depth) | Ports (I/O) | Procs (S/C) | Cont | Funcs | Time (s) | RSS (MB) | Out (KB) | Sanitizations |
|---:|---|---|---|:---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 1 | `tg_alu` | `adam-maj/tiny-gpu` (14,022) | GPU Arithmetic | Y | 45 | 1 (0) | 8/1 | 1/0 | 1 | 0 | 17.92 | 436 | 33.6 | strip_timescale |
| 2 | `tg_decoder` | `adam-maj/tiny-gpu` (14,022) | GPU Control | Y | 114 | 1 (0) | 4/14 | 1/0 | 0 | 0 | 18.26 | 470 | 99.9 | strip_timescale |
| 3 | `tg_lsu` | `adam-maj/tiny-gpu` (14,022) | GPU Memory/FSM | Y | 87 | 1 (0) | 11/7 | 1/0 | 0 | 0 | 18.05 | 460 | 58.2 | strip_timescale |
| 4 | `tg_registers` | `adam-maj/tiny-gpu` (14,022) | GPU Register File | Y | 70 | 1 (0) | 13/2 | 1/0 | 0 | 0 | 18.06 | 460 | 60.5 | strip_timescale |
| 5 | `p32_core` | `YosysHQ/picorv32` (4,396) | Full RV32IM CPU | Y | 1593 | 3 (1) | 9/18 | 11/8 | 27 | 0 | 33.28 | 903 | 1315.0 | adapt_sync_regfile_init, adapt_x_to_zero, strip_assertions, strip_sim_only_checks, strip_timescale |
| 6 | `p32_pcpi_div` | `YosysHQ/picorv32` (4,396) | CPU Divider | Y | 88 | 1 (0) | 6/4 | 2/0 | 2 | 0 | 18.06 | 461 | 73.8 | adapt_x_to_zero, strip_assertions, strip_sim_only_checks, strip_timescale |
| 7 | `p32_pcpi_mul` | `YosysHQ/picorv32` (4,396) | CPU Multiplier | Y | 124 | 1 (0) | 6/4 | 3/1 | 5 | 0 | 18.17 | 470 | 102.1 | strip_assertions, strip_sim_only_checks, strip_timescale |
| 8 | `p32_pcpi_fast_mul` | `YosysHQ/picorv32` (4,396) | CPU Multiplier | Y | 95 | 1 (0) | 6/4 | 2/1 | 9 | 0 | 17.95 | 465 | 78.1 | strip_assertions, strip_sim_only_checks, strip_timescale |
| 9 | `p32_axi_adapter` | `YosysHQ/picorv32` (4,396) | Bus Adapter | Y | 81 | 1 (0) | 13/13 | 1/0 | 13 | 0 | 18.00 | 459 | 56.4 | strip_assertions, strip_sim_only_checks, strip_timescale |
| 10 | `ibex_alu` | `lowRISC/ibex` (2,243) | CPU ALU | N | 1105 | 1 (0) | 6/5 | 0/11 | 58 | 0 | 63.41 | 665 | 560.6 | none |
| 11 | `ibex_branch_predict` | `lowRISC/ibex` (2,243) | CPU Frontend | N | 656 | 1 (0) | 5/2 | 0/1 | 12 | 0 | 60.43 | 580 | 409.8 | strip_assert_includes, strip_assertions |
| 12 | `serv_alu` | `olofk/serv` (1,954) | Bit-Serial CPU ALU | Y | 66 | 1 (0) | 11/2 | 1/0 | 10 | 0 | 17.79 | 438 | 41.0 | none |
| 13 | `serv_bufreg` | `olofk/serv` (1,954) | Bit-Serial CPU Datapath | Y | 81 | 1 (0) | 16/4 | 2/0 | 6 | 0 | 17.82 | 456 | 47.4 | none |
| 14 | `serv_decode` | `olofk/serv` (1,954) | Bit-Serial CPU Decoder | Y | 279 | 1 (0) | 3/44 | 1/1 | 54 | 0 | 18.94 | 502 | 187.6 | none |
| 15 | `serv_immdec` | `olofk/serv` (1,954) | Bit-Serial CPU Decoder | Y | 192 | 1 (0) | 8/5 | 1/0 | 6 | 0 | 17.75 | 441 | 50.0 | none |
| 16 | `tr_div` | `liangkangnan/tinyriscv` (1,596) | CPU Divider | Y | 179 | 1 (0) | 7/4 | 1/0 | 10 | 0 | 18.52 | 474 | 109.1 | none |
| 17 | `tr_id_ex` | `liangkangnan/tinyriscv` (1,596) | CPU Pipeline | Y | 186 | 14 (1) | 16/13 | 13/0 | 27 | 0 | 19.63 | 500 | 192.3 | none |
| 18 | `tr_if_id` | `liangkangnan/tinyriscv` (1,596) | CPU Pipeline | Y | 136 | 4 (1) | 6/3 | 3/0 | 7 | 0 | 18.73 | 459 | 52.4 | none |
| 19 | `tr_ex` | `liangkangnan/tinyriscv` (1,596) | CPU Execute | N | 821 | 1 (0) | 21/19 | 0/3 | 31 | 0 | 22.44 | 604 | 550.6 | none |
| 20 | `tr_rib` | `liangkangnan/tinyriscv` (1,596) | Bus Interconnect | N | 287 | 1 (0) | 24/23 | 0/2 | 1 | 0 | 19.28 | 488 | 148.9 | none |
| 21 | `h3_frontend` | `Wren6991/Hazard3` (1,156) | CPU Frontend (Mixed) | Y | 617 | 1 (0) | 26/29 | 6/4 | 73 | 0 | 20.74 | 570 | 427.7 | adapt_sync_reset |
| 22 | `h3_regfile_1w2r` | `Wren6991/Hazard3` (1,156) | CPU Register File | Y | 63 | 1 (0) | 7/2 | 1/0 | 3 | 0 | 18.36 | 450 | 64.7 | strip_vendor_attributes |
| 23 | `h3_priority_encode` | `Wren6991/Hazard3` (1,156) | Arbiter/Encoder | N | 78 | 3 (1) | 1/1 | 0/2 | 0 | 0 | 18.76 | 451 | 40.6 | none |
| 24 | `h3_onehot_prio_dyn` | `Wren6991/Hazard3` (1,156) | Arbiter/Encoder | N | 79 | 3 (1) | 2/1 | 0/4 | 0 | 0 | 18.51 | 460 | 59.9 | none |
| 25 | `h3_shift_barrel` | `Wren6991/Hazard3` (1,156) | Shifter | N | 48 | 1 (0) | 5/1 | 0/1 | 0 | 0 | 18.91 | 473 | 81.3 | strip_assertions |
| 26 | `cc_popcount` | `pulp-platform/common_cells` (831) | Bit Manipulation | N | 14 | 1 (0) | 1/1 | 0/1 | 0 | 0 | 18.25 | 432 | 15.9 | strip_sim_only_checks |
| 27 | `cc_gray_to_binary` | `pulp-platform/common_cells` (831) | Code Conversion | N | 9 | 1 (0) | 1/1 | 0/0 | 8 | 0 | 18.26 | 450 | 25.4 | none |
| 28 | `pf_div` | `projf/projf-explore` (808) | Fixed-Point Math | Y | 118 | 1 (0) | 5/6 | 1/2 | 0 | 0 | 18.68 | 472 | 107.3 | strip_timescale |
| 29 | `pf_sqrt_int` | `projf/projf-explore` (808) | Integer Math | Y | 48 | 1 (0) | 3/4 | 1/1 | 0 | 0 | 18.29 | 437 | 44.7 | strip_timescale |
| 30 | `pf_mul` | `projf/projf-explore` (808) | Fixed-Point Math | Y | 84 | 1 (0) | 5/5 | 1/0 | 0 | 0 | 18.39 | 460 | 69.6 | strip_timescale |
| 31 | `bsg_fifo_shift_datapath` | `bespoke-silicon-group/basejump_stl` (703) | FIFO/Queue (Mixed) | Y | 31 | 1 (0) | 3/1 | 4/4 | 2 | 0 | 18.36 | 437 | 44.6 | strip_bsg_abstract_module_macro |
| 32 | `bsg_fifo_reorder` | `bespoke-silicon-group/basejump_stl` (703) | FIFO/Queue | Y | 344 | 11 (2) | 7/6 | 5/0 | 34 | 0 | 19.13 | 490 | 149.4 | strip_assertions, strip_bsg_abstract_module_macro, strip_comment_directives, strip_sim_only_checks |
| 33 | `bsg_fifo_1r1w_small` | `bespoke-silicon-group/basejump_stl` (703) | FIFO/Queue | Y | 290 | 7 (3) | 5/3 | 4/0 | 27 | 0 | 18.68 | 483 | 120.7 | strip_assertions, strip_bsg_abstract_module_macro, strip_comment_directives, strip_sim_only_checks |
| 34 | `bsg_arb_round_robin` | `bespoke-silicon-group/basejump_stl` (703) | Arbiter/Encoder | Y | 389 | 3 (2) | 4/1 | 1/1 | 14 | 0 | 18.28 | 457 | 69.3 | strip_assertions, strip_bsg_abstract_module_macro, strip_comment_directives, strip_sim_only_checks |
| 35 | `bsg_sipo_full` | `bespoke-silicon-group/basejump_stl` (703) | Dataflow/SIPO | Y | 425 | 15 (3) | 5/3 | 9/0 | 30 | 0 | 19.85 | 511 | 213.6 | strip_assertions, strip_bsg_abstract_module_macro, strip_comment_directives, strip_sim_only_checks |
| 36 | `bsg_crossbar_o_by_i` | `bespoke-silicon-group/basejump_stl` (703) | Crossbar/Switch | N | 66 | 5 (1) | 2/1 | 0/0 | 176 | 0 | 21.74 | 590 | 442.5 | strip_bsg_abstract_module_macro |
| 37 | `bsg_popcount` | `bespoke-silicon-group/basejump_stl` (703) | Bit Manipulation | N | 40 | 3 (1) | 1/1 | 0/0 | 11 | 0 | 18.18 | 437 | 39.6 | strip_bsg_abstract_module_macro |
| 38 | `cvw_spi_fifo` | `openhwfoundation/cvw` (692) | FIFO/Queue | Y | 47 | 1 (0) | 9/5 | 2/0 | 9 | 0 | 18.37 | 437 | 37.3 | none |
| 39 | `cvw_tlblru` | `openhwfoundation/cvw` (692) | Cache/TLB Control | Y | 45 | 3 (1) | 5/1 | 1/0 | 9 | 0 | 17.67 | 438 | 41.3 | none |
| 40 | `cvw_priorityaomux` | `openhwfoundation/cvw` (692) | Arbiter/Encoder | N | 38 | 3 (1) | 2/2 | 0/0 | 12 | 0 | 17.16 | 441 | 52.6 | strip_comment_directives |
