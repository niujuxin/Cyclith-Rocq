// Two-state inputs only: a=0/1 -> y=0; a=2/3 -> y=1.
// Static don't-care in pattern only; input X/Z not an abstraction test.
module static_casez(input logic [1:0] a, output logic y);
  always_comb
    casez (a)
      2'b1?: y = 1;
      default: y = 0;
    endcase
endmodule
