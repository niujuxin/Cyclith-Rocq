// Representable asynchronous events, outside the synchronous target boundary.
module async_reset(input logic clk,rst,d, output logic q);
 always @(posedge clk or negedge rst) if(!rst) q<=0; else q<=d;
endmodule
