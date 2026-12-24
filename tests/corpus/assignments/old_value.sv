// Rising edges: rst=1 -> q=r=0; rst=0,d=1 -> q=1,r=0;
// next d=2 -> q=2,r=1. Reset must precede observations.
module nba_old(input logic clk,rst, input logic [1:0] d,
               output logic [1:0] q,r);
  always_ff @(posedge clk)
    if (rst) begin q <= 0; r <= 0; end
    else begin q <= d; r <= q; end
endmodule
