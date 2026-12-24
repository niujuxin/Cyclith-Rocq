module two_clocks(input wire clk_a,clk_b,d, output logic q,r);
 always @(posedge clk_a) q<=d;
 always @(posedge clk_b) r<=d;
endmodule
