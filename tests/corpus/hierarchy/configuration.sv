// Default W=2,BIAS=1: a=2 -> y=3, index_width=2 ($clog2(3)).
// With W=1,BIAS=0: a=1 -> y=1,index_width=1.
module value_parameters #(parameter int W=2, parameter BIAS=1)
 (input wire [W-1:0] a, output wire [W-1:0] y,
  output wire [1:0] index_width);
  localparam int N = W+1;
  localparam int I = $clog2(N);
  assign y = a + BIAS;
  assign index_width = I;
endmodule
