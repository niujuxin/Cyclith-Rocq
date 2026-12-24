// Overlapping unique case: simulator diagnostic, not a Cyclith rejection result.
module qualifier_overlap(input logic [1:0] a,output logic y);
 always @* unique casez(a)
   2'b1?:y=1;
   2'b?1:y=0;
   default:y=0;
 endcase
endmodule
