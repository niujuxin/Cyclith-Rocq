module casex_case(input logic [1:0] a, output logic y);
 always @* casex(a) 2'b1x:y=1; default:y=0; endcase
endmodule
