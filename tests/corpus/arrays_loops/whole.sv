module array_pass(input wire [1:0] a[0:1], output wire [1:0] y[0:1]);
 assign y=a;
endmodule
module whole_arrays(input wire [3:0] a, output wire [3:0] y);
 wire [1:0] words[0:1],result[0:1];
 assign words[0]=a[3:2]; assign words[1]=a[1:0];
 array_pass child(.a(words),.y(result));
 assign y={result[0],result[1]};
endmodule
