module missing_package(output wire y);
 import absent_package::*;
 assign y=VALUE;
endmodule
