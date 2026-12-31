# Cyclith Benchmark Suite — Certification Summary

Command: `Cyclith --emit-mtrs --kernel-check` | Entries: **91** (69 complete_designs + 22 misc) | Expected-PASS certified: **75/75** | Matched expectation: **91/91**

Certification time (passing modules): median **18.31s**, max **64.82s** | Peak RSS: median **460 MB**, max **928 MB**

## Complete Designs (5 Repositories, 59 Raw Modules + Variants)

| Repository | Variant | Passed / Total |
|---|---|---:|
| `adam-maj/tiny-gpu` | raw | 6/12 |
| `adam-maj/tiny-gpu` | `ieee_fixed` | 8/12 |
| `olofk/serv` | raw | 17/18 |
| `liangkangnan/tinyriscv` | raw | 12/12 |
| `YosysHQ/picorv32` | raw | 5/8 |
| `YosysHQ/picorv32` | `v4_adapted` | 6/8 |
| `ultraembedded/core_ddr3_controller` | raw | 7/9 |
| `ultraembedded/core_ddr3_controller` | `ieee_fixed` | 9/9 |
| **TOTAL** | raw | **47/59** |
| **TOTAL** | fixed+adapted | **52/59** |

| # | ID | Variant | Repo | Seq | Code LoC | Inst (Depth) | Ports (I/O) | Status | Time (s) | RSS (MB) | Out (KB) | Note / Reason |
|---:|---|---|---|:---:|---:|---:|---:|:---:|---:|---:|---:|---|
| 1 | `tg_alu` | `raw` | `adam-maj/tiny-gpu` | Y | 45 | 1 (0) | 8/1 | PASS | 17.79 | 436 | 33.6 | strip_timescale |
| 2 | `tg_decoder` | `raw` | `adam-maj/tiny-gpu` | Y | 114 | 1 (0) | 4/14 | PASS | 18.09 | 469 | 99.9 | strip_timescale |
| 3 | `tg_lsu` | `raw` | `adam-maj/tiny-gpu` | Y | 87 | 1 (0) | 11/7 | PASS | 18.02 | 460 | 58.2 | strip_timescale |
| 4 | `tg_registers` | `raw` | `adam-maj/tiny-gpu` | Y | 70 | 1 (0) | 13/2 | PASS | 18.00 | 461 | 60.6 | strip_timescale |
| 5 | `tg_pc` | `raw` | `adam-maj/tiny-gpu` | Y | 44 | 1 (0) | 10/1 | PASS | 17.77 | 436 | 37.2 | strip_timescale |
| 6 | `tg_dispatch` | `raw` | `adam-maj/tiny-gpu` | Y | 66 | 1 (0) | 5/5 | PASS | 17.91 | 459 | 69.9 | strip_timescale |
| 7 | `tg_dcr` | `raw` | `adam-maj/tiny-gpu` | Y | 20 | - | - | EXP_FAIL | - | - | - | upstream IEEE-1800 violation: misplaced trailing comma in port list |
| 8 | `tg_dcr__ieee_fixed` | `ieee_fixed` | `adam-maj/tiny-gpu` | Y | 20 | 1 (0) | 4/1 | PASS | 17.64 | 431 | 15.8 | strip_timescale |
| 9 | `tg_scheduler` | `raw` | `adam-maj/tiny-gpu` | Y | 78 | - | - | EXP_FAIL | - | - | - | upstream IEEE-1800 violation: misplaced trailing comma in parameter list |
| 10 | `tg_scheduler__ieee_fixed` | `ieee_fixed` | `adam-maj/tiny-gpu` | Y | 78 | - | - | EXP_FAIL | - | - | - | unsupported statement: Break |
| 11 | `tg_fetcher` | `raw` | `adam-maj/tiny-gpu` | Y | 50 | - | - | EXP_FAIL | - | - | - | upstream IEEE-1800 violation: misplaced trailing comma in port list |
| 12 | `tg_fetcher__ieee_fixed` | `ieee_fixed` | `adam-maj/tiny-gpu` | Y | 50 | 1 (0) | 6/4 | PASS | 17.70 | 437 | 35.0 | strip_timescale |
| 13 | `tg_controller` | `raw` | `adam-maj/tiny-gpu` | Y | 105 | - | - | EXP_FAIL | - | - | - | upstream IEEE-1800 violation: scalar 0 assigned to unpacked array |
| 14 | `tg_controller__ieee_fixed` | `ieee_fixed` | `adam-maj/tiny-gpu` | Y | 109 | - | - | EXP_FAIL | - | - | - | unsupported statement: Break |
| 15 | `tg_core` | `raw` | `adam-maj/tiny-gpu` | Y | 664 | - | - | EXP_FAIL | - | - | - | upstream IEEE-1800 violation: misplaced trailing comma in submodule/port list |
| 16 | `tg_core__ieee_fixed` | `ieee_fixed` | `adam-maj/tiny-gpu` | Y | 664 | - | - | EXP_FAIL | - | - | - | unsupported statement: Break |
| 17 | `tg_gpu` | `raw` | `adam-maj/tiny-gpu` | Y | 1024 | - | - | EXP_FAIL | - | - | - | upstream IEEE-1800 violation: misplaced trailing comma in submodule/port list |
| 18 | `tg_gpu__ieee_fixed` | `ieee_fixed` | `adam-maj/tiny-gpu` | Y | 1028 | - | - | EXP_FAIL | - | - | - | unsupported statement: Break |
| 19 | `serv_aligner` | `raw` | `olofk/serv` | Y | 58 | 1 (0) | 6/4 | PASS | 17.65 | 449 | 28.3 | none |
| 20 | `serv_alu` | `raw` | `olofk/serv` | Y | 66 | 1 (0) | 11/2 | PASS | 17.67 | 437 | 41.0 | none |
| 21 | `serv_bufreg` | `raw` | `olofk/serv` | Y | 81 | 1 (0) | 16/4 | PASS | 17.66 | 456 | 47.4 | none |
| 22 | `serv_bufreg2` | `raw` | `olofk/serv` | Y | 84 | 1 (0) | 14/4 | PASS | 17.75 | 460 | 56.4 | none |
| 23 | `serv_compdec` | `raw` | `olofk/serv` | Y | 152 | 1 (0) | 3/2 | PASS | 18.19 | 479 | 129.4 | none |
| 24 | `serv_csr` | `raw` | `olofk/serv` | Y | 134 | 1 (0) | 25/3 | PASS | 18.01 | 466 | 80.9 | none |
| 25 | `serv_ctrl` | `raw` | `olofk/serv` | Y | 96 | 1 (0) | 16/3 | PASS | 17.90 | 460 | 54.2 | none |
| 26 | `serv_debug` | `raw` | `olofk/serv` | Y | 324 | - | - | EXP_FAIL | - | - | - | SyncBoundaryError: DeclarationInitItem (DEBUG=1 only) |
| 27 | `serv_decode` | `raw` | `olofk/serv` | Y | 279 | 1 (0) | 3/44 | PASS | 18.86 | 502 | 187.6 | none |
| 28 | `serv_immdec` | `raw` | `olofk/serv` | Y | 192 | 1 (0) | 8/5 | PASS | 17.81 | 441 | 50.0 | none |
| 29 | `serv_mem_if` | `raw` | `olofk/serv` | Y | 47 | 1 (0) | 8/3 | PASS | 17.91 | 436 | 34.3 | none |
| 30 | `serv_rf_if` | `raw` | `olofk/serv` | N | 125 | 1 (0) | 23/12 | PASS | 17.91 | 459 | 58.9 | none |
| 31 | `serv_rf_ram` | `raw` | `olofk/serv` | Y | 45 | 1 (0) | 6/1 | PASS | 17.69 | 449 | 22.5 | none |
| 32 | `serv_rf_ram_if` | `raw` | `olofk/serv` | Y | 141 | 1 (0) | 13/8 | PASS | 18.01 | 460 | 81.9 | none |
| 33 | `serv_state` | `raw` | `olofk/serv` | Y | 176 | 1 (0) | 23/23 | PASS | 18.29 | 476 | 109.9 | none |
| 34 | `serv_top` | `raw` | `olofk/serv` | Y | 2393 | 11 (1) | 12/21 | PASS | 29.09 | 696 | 732.3 | none |
| 35 | `serv_rf_top` | `raw` | `olofk/serv` | Y | 2790 | 14 (2) | 9/11 | PASS | 34.57 | 766 | 856.0 | none |
| 36 | `serv_synth_wrapper` | `raw` | `olofk/serv` | Y | 2660 | 13 (2) | 8/11 | PASS | 32.98 | 757 | 831.1 | none |
| 37 | `tr_pc_reg` | `raw` | `liangkangnan/tinyriscv` | Y | 34 | 1 (0) | 6/1 | PASS | 17.94 | 433 | 21.2 | none |
| 38 | `tr_ctrl` | `raw` | `liangkangnan/tinyriscv` | N | 40 | 1 (0) | 7/3 | PASS | 18.09 | 450 | 26.2 | none |
| 39 | `tr_regs` | `raw` | `liangkangnan/tinyriscv` | Y | 64 | 1 (0) | 10/3 | PASS | 18.11 | 438 | 39.0 | none |
| 40 | `tr_csr_reg` | `raw` | `liangkangnan/tinyriscv` | Y | 178 | 1 (0) | 10/6 | PASS | 18.44 | 467 | 91.0 | none |
| 41 | `tr_if_id` | `raw` | `liangkangnan/tinyriscv` | Y | 136 | 4 (1) | 6/3 | PASS | 18.22 | 459 | 52.5 | none |
| 42 | `tr_id` | `raw` | `liangkangnan/tinyriscv` | N | 274 | 1 (0) | 7/16 | PASS | 18.68 | 491 | 177.4 | none |
| 43 | `tr_id_ex` | `raw` | `liangkangnan/tinyriscv` | Y | 186 | 14 (1) | 16/13 | PASS | 19.61 | 500 | 192.4 | none |
| 44 | `tr_ex` | `raw` | `liangkangnan/tinyriscv` | N | 821 | 1 (0) | 21/19 | PASS | 21.60 | 604 | 550.7 | none |
| 45 | `tr_div` | `raw` | `liangkangnan/tinyriscv` | Y | 179 | 1 (0) | 7/4 | PASS | 18.35 | 474 | 109.1 | none |
| 46 | `tr_clint` | `raw` | `liangkangnan/tinyriscv` | Y | 184 | 1 (0) | 14/7 | PASS | 18.40 | 470 | 100.7 | none |
| 47 | `tr_rib` | `raw` | `liangkangnan/tinyriscv` | N | 287 | 1 (0) | 24/23 | PASS | 18.89 | 488 | 149.0 | none |
| 48 | `tr_tinyriscv` | `raw` | `liangkangnan/tinyriscv` | Y | 2306 | 27 (2) | 11/6 | PASS | 47.74 | 928 | 1368.3 | none |
| 49 | `p32_core` | `raw` | `YosysHQ/picorv32` | Y | 2689 | - | - | EXP_FAIL | - | - | - | source form outside restricted profile: TaskDeclaration |
| 50 | `p32_regs` | `raw` | `YosysHQ/picorv32` | Y | 2689 | 1 (0) | 6/2 | PASS | 18.12 | 432 | 18.5 | strip_assertions, strip_comment_directives, strip_timescale, strip_vendor_attributes |
| 51 | `p32_pcpi_mul` | `raw` | `YosysHQ/picorv32` | Y | 2689 | 1 (0) | 6/4 | PASS | 18.63 | 475 | 103.2 | strip_assertions, strip_comment_directives, strip_timescale, strip_vendor_attributes |
| 52 | `p32_pcpi_fast_mul` | `raw` | `YosysHQ/picorv32` | Y | 2689 | 1 (0) | 6/4 | PASS | 18.40 | 467 | 78.9 | strip_assertions, strip_comment_directives, strip_timescale, strip_vendor_attributes |
| 53 | `p32_pcpi_div` | `raw` | `YosysHQ/picorv32` | Y | 2689 | 1 (0) | 6/4 | PASS | 18.33 | 463 | 74.0 | strip_assertions, strip_comment_directives, strip_timescale, strip_vendor_attributes |
| 54 | `p32_axi` | `raw` | `YosysHQ/picorv32` | Y | 2689 | - | - | EXP_FAIL | - | - | - | source form outside restricted profile: TaskDeclaration (via picorv32) |
| 55 | `p32_axi_adapter` | `raw` | `YosysHQ/picorv32` | Y | 2689 | 1 (0) | 13/13 | PASS | 18.14 | 460 | 56.9 | strip_assertions, strip_comment_directives, strip_timescale, strip_vendor_attributes |
| 56 | `p32_wb` | `raw` | `YosysHQ/picorv32` | Y | 2689 | - | - | EXP_FAIL | - | - | - | source form outside restricted profile: TaskDeclaration (via picorv32) |
| 57 | `p32_core__v4_adapted` | `v4_adapted` | `YosysHQ/picorv32` | Y | 1593 | 3 (1) | 9/18 | PASS | 30.86 | 903 | 1315.1 | none |
| 58 | `p32_pcpi_div__v4_adapted` | `v4_adapted` | `YosysHQ/picorv32` | Y | 88 | 1 (0) | 6/4 | PASS | 18.33 | 461 | 73.8 | none |
| 59 | `ddr3_ddr3_axi` | `raw` | `ultraembedded/core_ddr3_controller` | Y | 1701 | - | - | EXP_FAIL | - | - | - | upstream IEEE-1800 violation: identifier awvalid_w used before declaration |
| 60 | `ddr3_ddr3_axi__ieee_fixed` | `ieee_fixed` | `ultraembedded/core_ddr3_controller` | Y | 1702 | 9 (3) | 21/24 | PASS | 30.74 | 724 | 772.8 | strip_comment_directives |
| 61 | `ddr3_ddr3_axi_pmem` | `raw` | `ultraembedded/core_ddr3_controller` | Y | 1701 | - | - | EXP_FAIL | - | - | - | upstream IEEE-1800 violation: identifier awvalid_w used before declaration |
| 62 | `ddr3_ddr3_axi_pmem__ieee_fixed` | `ieee_fixed` | `ultraembedded/core_ddr3_controller` | Y | 1702 | 3 (1) | 23/16 | PASS | 19.85 | 509 | 266.5 | strip_comment_directives |
| 63 | `ddr3_ddr3_axi_pmem_fifo` | `raw` | `ultraembedded/core_ddr3_controller` | Y | 1701 | 1 (0) | 5/3 | PASS | 18.19 | 437 | 39.6 | strip_comment_directives |
| 64 | `ddr3_ddr3_axi_retime` | `raw` | `ultraembedded/core_ddr3_controller` | Y | 1701 | 6 (1) | 29/27 | PASS | 19.60 | 517 | 249.3 | strip_comment_directives |
| 65 | `ddr3_ddr3_axi_retime_fifo` | `raw` | `ultraembedded/core_ddr3_controller` | Y | 1701 | 1 (0) | 5/3 | PASS | 18.02 | 437 | 39.4 | strip_comment_directives |
| 66 | `ddr3_ddr3_core` | `raw` | `ultraembedded/core_ddr3_controller` | Y | 1701 | 4 (2) | 13/19 | PASS | 21.44 | 541 | 387.6 | strip_comment_directives |
| 67 | `ddr3_ddr3_fifo` | `raw` | `ultraembedded/core_ddr3_controller` | Y | 1701 | 1 (0) | 5/3 | PASS | 18.13 | 437 | 39.5 | strip_comment_directives |
| 68 | `ddr3_ddr3_dfi_seq` | `raw` | `ultraembedded/core_ddr3_controller` | Y | 1701 | 2 (1) | 11/16 | PASS | 19.21 | 502 | 190.2 | strip_comment_directives |
| 69 | `ddr3_ddr3_dfi_fifo` | `raw` | `ultraembedded/core_ddr3_controller` | Y | 1701 | 1 (0) | 5/3 | PASS | 18.13 | 437 | 39.4 | strip_comment_directives |

## Misc Suite (6 Repositories, 22 Modules — 22/22 PASS)

| # | ID | Variant | Repo | Seq | Code LoC | Inst (Depth) | Ports (I/O) | Status | Time (s) | RSS (MB) | Out (KB) | Note / Reason |
|---:|---|---|---|:---:|---:|---:|---:|:---:|---:|---:|---:|---|
| 1 | `ibex_alu` | `raw` | `lowRISC/ibex` | N | 1105 | 1 (0) | 6/5 | PASS | 64.82 | 673 | 560.6 | none |
| 2 | `ibex_branch_predict` | `raw` | `lowRISC/ibex` | N | 656 | 1 (0) | 5/2 | PASS | 61.15 | 580 | 409.8 | strip_assert_includes, strip_assertions |
| 3 | `h3_frontend` | `scope_adapted` | `Wren6991/Hazard3` | Y | 617 | 1 (0) | 26/29 | PASS | 21.38 | 570 | 427.7 | adapt_sync_reset |
| 4 | `h3_regfile_1w2r` | `raw` | `Wren6991/Hazard3` | Y | 63 | 1 (0) | 7/2 | PASS | 18.36 | 450 | 64.8 | strip_vendor_attributes |
| 5 | `h3_priority_encode` | `raw` | `Wren6991/Hazard3` | N | 78 | 3 (1) | 1/1 | PASS | 18.41 | 450 | 40.1 | none |
| 6 | `h3_onehot_prio_dyn` | `raw` | `Wren6991/Hazard3` | N | 79 | 3 (1) | 2/1 | PASS | 18.51 | 460 | 59.9 | none |
| 7 | `h3_shift_barrel` | `raw` | `Wren6991/Hazard3` | N | 48 | 1 (0) | 5/1 | PASS | 18.67 | 474 | 81.3 | strip_assertions |
| 8 | `cc_popcount` | `raw` | `pulp-platform/common_cells` | N | 14 | 1 (0) | 1/1 | PASS | 18.05 | 432 | 15.9 | strip_sim_only_checks |
| 9 | `cc_gray_to_binary` | `raw` | `pulp-platform/common_cells` | N | 9 | 1 (0) | 1/1 | PASS | 18.01 | 450 | 25.4 | none |
| 10 | `pf_div` | `raw` | `projf/projf-explore` | Y | 118 | 1 (0) | 5/6 | PASS | 18.60 | 471 | 107.2 | strip_timescale |
| 11 | `pf_sqrt_int` | `raw` | `projf/projf-explore` | Y | 48 | 1 (0) | 3/4 | PASS | 18.31 | 437 | 44.8 | strip_timescale |
| 12 | `pf_mul` | `raw` | `projf/projf-explore` | Y | 84 | 1 (0) | 5/5 | PASS | 18.42 | 461 | 69.6 | strip_timescale |
| 13 | `bsg_fifo_shift_datapath` | `raw` | `bespoke-silicon-group/basejump_stl` | Y | 31 | 1 (0) | 3/1 | PASS | 18.27 | 438 | 44.7 | strip_bsg_abstract_module_macro |
| 14 | `bsg_fifo_reorder` | `raw` | `bespoke-silicon-group/basejump_stl` | Y | 344 | 11 (2) | 7/6 | PASS | 18.96 | 489 | 149.4 | strip_assertions, strip_bsg_abstract_module_macro, strip_comment_directives, strip_sim_only_checks |
| 15 | `bsg_fifo_1r1w_small` | `raw` | `bespoke-silicon-group/basejump_stl` | Y | 290 | 7 (3) | 5/3 | PASS | 18.90 | 482 | 120.7 | strip_assertions, strip_bsg_abstract_module_macro, strip_comment_directives, strip_sim_only_checks |
| 16 | `bsg_arb_round_robin` | `raw` | `bespoke-silicon-group/basejump_stl` | Y | 389 | 3 (2) | 4/1 | PASS | 18.57 | 457 | 69.3 | strip_assertions, strip_bsg_abstract_module_macro, strip_comment_directives, strip_sim_only_checks |
| 17 | `bsg_sipo_full` | `raw` | `bespoke-silicon-group/basejump_stl` | Y | 425 | 15 (3) | 5/3 | PASS | 19.68 | 511 | 213.1 | strip_assertions, strip_bsg_abstract_module_macro, strip_comment_directives, strip_sim_only_checks |
| 18 | `bsg_crossbar_o_by_i` | `raw` | `bespoke-silicon-group/basejump_stl` | N | 66 | 5 (1) | 2/1 | PASS | 21.29 | 589 | 442.3 | strip_bsg_abstract_module_macro |
| 19 | `bsg_popcount` | `raw` | `bespoke-silicon-group/basejump_stl` | N | 40 | 3 (1) | 1/1 | PASS | 18.31 | 437 | 39.6 | strip_bsg_abstract_module_macro |
| 20 | `cvw_spi_fifo` | `raw` | `openhwfoundation/cvw` | Y | 47 | 1 (0) | 9/5 | PASS | 18.11 | 437 | 37.3 | none |
| 21 | `cvw_tlblru` | `raw` | `openhwfoundation/cvw` | Y | 45 | 3 (1) | 5/1 | PASS | 17.26 | 438 | 41.4 | none |
| 22 | `cvw_priorityaomux` | `raw` | `openhwfoundation/cvw` | N | 38 | 3 (1) | 2/2 | PASS | 17.11 | 441 | 52.6 | strip_comment_directives |
