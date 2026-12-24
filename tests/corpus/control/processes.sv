module comb_processes(input logic [1:0] a, output wire [1:0] y,z);
 logic [1:0] t,u;
 // Consumer declared before producer, across both wildcard syntax spellings.
 always @(*) u=t^2'b10;
 always_comb t=a+2'd1;
 assign y=u;
 assign z=(a+2'd1)^2'b10;
endmodule
