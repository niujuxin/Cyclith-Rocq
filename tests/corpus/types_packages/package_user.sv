// Compile constants.sv first; a=1 -> y=3; a=2 -> y=0.
module package_user(input wire [1:0] a, output wire [1:0] y);
  import tiny_constants::*;
  word_t value;
  assign value = tiny_constants::transform(a);
  assign y = value;
endmodule
