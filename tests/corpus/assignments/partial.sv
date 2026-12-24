// Reset edge -> q=0. Next d=4'b1010 -> q=4'b1001.
module nba_partial(input logic clk,rst, input logic [3:0] d,
                   output logic [3:0] q);
  always_ff @(posedge clk)
    if (rst) q <= 0;
    else begin q <= d; q[1:0] <= 2'b01; end
endmodule
