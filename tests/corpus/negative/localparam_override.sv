module constant_child #(parameter W=2, localparam N=W+1)(output wire y);
 assign y=N==3;
endmodule
module localparam_override(output wire y);
 constant_child #(.N(4)) child(y);
endmodule
