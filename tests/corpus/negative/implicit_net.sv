// Profile rejection: undeclared implicit net, although Icarus accepts it.
module implicit_net(input wire a, output wire y);
 assign undeclared=a;
 assign y=undeclared;
endmodule
