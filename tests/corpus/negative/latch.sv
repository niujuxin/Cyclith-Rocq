// Profile rejection: missing assignment infers storage.
module latch_case(input logic en,a, output logic y);
 always @* if(en) y=a;
endmodule
