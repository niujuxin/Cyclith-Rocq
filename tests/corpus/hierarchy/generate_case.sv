// MODE=0 -> y=a; MODE=1 -> y=~a; default -> y=0.
module generated_case #(parameter MODE=1)
 (input wire [1:0] a, output wire [1:0] y);
  genvar j;
  generate
    for (j=0; j<2; j=j+1) begin : lane
      case (MODE)
        0: assign y[j] = a[j];
        1: assign y[j] = ~a[j];
        default: assign y[j] = 1'b0;
      endcase
    end
  endgenerate
endmodule
