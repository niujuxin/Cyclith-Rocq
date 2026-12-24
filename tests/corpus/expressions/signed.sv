// Minimal module/assign shell. a=2'b11: extended=3'b111, shifted=2'b11.
module signed_value(input wire signed [1:0] a,
                    output wire signed [2:0] extended,
                    output wire signed [1:0] shifted);
  assign extended = a;
  assign shifted = a >>> 1;
endmodule
