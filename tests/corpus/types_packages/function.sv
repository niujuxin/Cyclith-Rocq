// Pure function: a=3 -> y=0; a=1 -> y=2 (two-bit wrap).
module pure_function(input wire [1:0] a, output wire [1:0] y);
  function automatic logic [1:0] increment(input logic [1:0] x);
    return x + 2'd1;
  endfunction
  assign y = increment(a);
endmodule
