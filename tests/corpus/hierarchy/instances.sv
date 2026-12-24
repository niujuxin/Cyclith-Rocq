// Reset -> a=b=0; ena=1,enb=0 edge -> a=1,b=0; then 0,1 -> a=b=1.
module tiny_child(input logic clk,rst,en, output logic q);
  always_ff @(posedge clk)
    if (rst) q <= 0; else if (en) q <= ~q;
endmodule
module independent_instances(input wire clk,rst,ena,enb, output wire a,b);
  tiny_child first(.clk(clk),.rst(rst),.en(ena),.q(a));
  tiny_child second(clk,rst,enb,b);
endmodule
module implicit_instances(input wire clk,rst,en, output wire q);
  tiny_child child(.*);
endmodule
