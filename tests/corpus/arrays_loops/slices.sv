// a=4'b1001: base=0 -> up=1,down=1; base=2 -> up=2,down=2.
// Only base 0 or 2 is admitted to keep both selections in range.
module indexed_slices(input wire [3:0] a, input wire [1:0] base,
                      output wire [1:0] up,down);
  assign up = a[base +: 2];
  assign down = a[(base+2'd1) -: 2];
endmodule
