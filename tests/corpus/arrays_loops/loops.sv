// a=4'b1001 -> y=2'b11; a=0 -> y=0. Exactly two iterations.
module finite_loop(input logic [3:0] a, output logic [1:0] y);
  always_comb begin
    y = 0;
    for (int i=0; i<2; i=i+1) y = y ^ a[2*i +: 2];
  end
endmodule
