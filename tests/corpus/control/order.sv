// a=2 -> y=3; consumer precedes producer. No feedback.
module comb_order(input wire [1:0] a, output wire [1:0] y);
  wire [1:0] t;
  assign y = t + 2'd1;
  assign t = a;
endmodule
