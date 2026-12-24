// Default SELECT=1: a=2'b10 -> y=2'b01. SELECT=0: y=a.
module generated_lanes #(parameter SELECT=1)
 (input wire [1:0] a, output wire [1:0] y);
  generate
    for (genvar i=0; i<2; i=i+1) begin : lane
      if (SELECT) begin : invert
        assign y[i] = ~a[i];
      end else assign y[i] = a[i];
    end
  endgenerate
endmodule
