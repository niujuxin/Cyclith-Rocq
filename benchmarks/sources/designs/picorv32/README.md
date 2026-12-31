# Original PicoRV32 core

The RTL is based on the CPU implementation downloaded by
[`YosysHQ/riscv-formal/cores/picorv32/Makefile`](https://github.com/YosysHQ/riscv-formal/blob/c992aa61fdfe0846c5ed90324c596202a1c69b76/cores/picorv32/Makefile).
That Makefile fetches the core from `YosysHQ/picorv32`.

- Source: https://github.com/YosysHQ/picorv32/blob/ef203c2b0a3fb793280f5114941416c425c5b461/picorv32.v
- Upstream revision: `ef203c2b0a3fb793280f5114941416c425c5b461`
- Original upstream SHA-256: `0836050971b3c6cdd28ac3b1e5719a67fb645161912bef1e472e63995ceb0622`
- License: ISC-style permission notice retained in the source header.

Each module has its own source file:

| File | Module |
| --- | --- |
| `picorv32.sv` | CPU with native memory interface |
| `picorv32_regs.sv` | Optional external register file |
| `picorv32_pcpi_mul.sv` | Iterative multiplier |
| `picorv32_pcpi_fast_mul.sv` | Fast multiplier |
| `picorv32_pcpi_div.sv` | Divider |
| `picorv32_axi.sv` | AXI CPU variant |
| `picorv32_axi_adapter.sv` | Native-memory to AXI adapter |
| `picorv32_wb.sv` | Wishbone CPU variant |

The local sources omit formal/RVFI instrumentation, assertions, debug signals
and printing, and the simulation timescale directive. Functional parameters,
interfaces and datapath/control logic are retained. The `REGS_INIT_ZERO`
initialization and the `PICORV32_REGS` external register-file option remain
available.

Compile the default CPU with Icarus Verilog:

```sh
iverilog -g2012 -s picorv32 -t null benchmarks/picorv32-original/*.sv
```
