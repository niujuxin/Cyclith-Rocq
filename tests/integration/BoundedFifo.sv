// Synchronous-reset bounded FIFO exercising assignment-style integer loops,
// neighbouring-element reads, debug override, and disjoint mixed edge/comb
// ownership on the same unpacked-array symbols (adapted from hazard3_frontend.sv,
// Luke Wren, Copyright 2021-2022, SPDX-License-Identifier: Apache-2.0).
module BoundedFifo #(
    parameter W_DATA = 32,
    parameter FIFO_DEPTH = 2,
    parameter EXTENSION_C = 1
) (
    input wire clk, rst_n,
    input wire [W_DATA-1:0] mem_data, dbg_instr_data,
    input wire mem_or_pmp_err,
    input wire [1:0] mem_break_any, mem_break_d_mode, mem_data_predbranch,
    input wire [1:0] mem_data_hwvld,
    input wire fifo_pop, fifo_push, fifo_dbg_inject, jump_now,
    output reg [W_DATA-1:0] fifo_mem [0:FIFO_DEPTH],
    output reg fifo_err [0:FIFO_DEPTH],
    output reg [1:0] fifo_break_any [0:FIFO_DEPTH],
    output reg [1:0] fifo_break_d_mode [0:FIFO_DEPTH],
    output reg [1:0] fifo_predbranch [0:FIFO_DEPTH],
    output reg [1:0] fifo_valid_hw [0:FIFO_DEPTH],
    output reg fifo_valid [0:FIFO_DEPTH],
    output reg fifo_valid_m1 [0:FIFO_DEPTH]
);
always @* begin: boundary_conditions
    integer i;
    fifo_mem[FIFO_DEPTH] = mem_data;
    fifo_predbranch[FIFO_DEPTH] = 2'b00;
    fifo_err[FIFO_DEPTH] = 1'b0;
    fifo_break_any[FIFO_DEPTH] = 2'b00;
    fifo_break_d_mode[FIFO_DEPTH] = 2'b00;
    for (i = 0; i <= FIFO_DEPTH; i = i + 1) begin
        fifo_valid[i] = |EXTENSION_C ? |fifo_valid_hw[i] : fifo_valid_hw[i][0];
        if (i == 0) begin
            fifo_valid_m1[i] = 1'b1;
        end else begin
            fifo_valid_m1[i] = fifo_valid[i - 1];
        end
    end
end

always @(posedge clk) begin: fifo_update
    integer i;
    if (!rst_n) begin
        for (i = 0; i < FIFO_DEPTH; i = i + 1) begin
            fifo_valid_hw[i] <= 2'b00;
            fifo_mem[i] <= 32'd0;
            fifo_err[i] <= 1'b0;
            fifo_break_any[i] <= 2'b00;
            fifo_break_d_mode[i] <= 2'b00;
            fifo_predbranch[i] <= 2'b00;
        end
        fifo_valid_hw[FIFO_DEPTH] <= 2'b00;
    end else begin
        for (i = 0; i < FIFO_DEPTH; i = i + 1) begin
            if (fifo_pop || (fifo_push && !fifo_valid[i])) begin
                fifo_mem[i] <= fifo_valid[i + 1] ? fifo_mem[i + 1] : mem_data;
                fifo_err[i] <= fifo_valid[i + 1] ? fifo_err[i + 1] : mem_or_pmp_err;
                fifo_break_any[i] <= fifo_valid[i + 1] ? fifo_break_any[i + 1] : mem_break_any;
                fifo_break_d_mode[i] <= fifo_valid[i + 1] ? fifo_break_d_mode[i + 1] : mem_break_d_mode;
                fifo_predbranch[i] <= fifo_valid[i + 1] ? fifo_predbranch[i + 1] : mem_data_predbranch;
            end
            fifo_valid_hw[i] <=
                jump_now ? 2'h0 :
                fifo_valid[i + 1] && fifo_pop ? fifo_valid_hw[i + 1] :
                fifo_valid[i] && fifo_pop ? mem_data_hwvld & {2{fifo_push}} :
                fifo_valid[i] ? fifo_valid_hw[i] :
                fifo_push && !fifo_pop && fifo_valid_m1[i] ? mem_data_hwvld : 2'h0;
        end
        if (fifo_dbg_inject) begin
            fifo_mem[0] <= dbg_instr_data;
            fifo_err[0] <= 1'b0;
            fifo_predbranch[0] <= 2'b00;
            fifo_break_any[0] <= 2'b00;
            fifo_break_d_mode[0] <= 2'b00;
            fifo_valid_hw[0] <= jump_now ? 2'b00 : 2'b11;
        end
        fifo_valid_hw[FIFO_DEPTH] <= 2'b00;
    end
end
endmodule
