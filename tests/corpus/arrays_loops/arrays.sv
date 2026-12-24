// a=4'b1001: index=0 -> y=1; index=1 -> y=2.
module array_index(input wire [1:0][1:0] a, input wire index,
                   output wire [1:0] y);
  wire [1:0] cells [0:1];
  assign cells[0] = a[0];
  assign cells[1] = a[1];
  assign y = cells[index];
endmodule
