// Reset -> q=0. Next a=4'b1001 -> q=4'b1001 after NBA commit.
module loop_nba(input logic clk,rst, input logic [3:0] a,
                output logic [3:0] q);
  always_ff @(posedge clk)
    if (rst) q <= 0;
    else for (int i=0; i<2; i=i+1) q[2*i +: 2] <= a[2*i +: 2];
endmodule
