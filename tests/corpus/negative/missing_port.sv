module needs_name(input wire a,output wire y);assign y=a;endmodule
module missing_port(output wire y);
 needs_name child(.*);
endmodule
