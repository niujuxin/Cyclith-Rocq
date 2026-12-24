// b must be nonzero. a=3,b=2 -> quotient=1,remainder=1.
module divmod_small(input wire [1:0] a,b, output wire [1:0] quotient,remainder,
 output wire signed [1:0] signed_q,signed_r);
  assign quotient = a / b;
  assign remainder = a % b;
  assign signed_q = $signed(a) / $signed(b);
  assign signed_r = $signed(a) % $signed(b);
endmodule
