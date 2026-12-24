module integral_queries(input wire [3:0] a, output wire [31:0] count,
 output wire one,zeroone, output wire [31:0] shape,clogs);
 assign count=$countones(a); assign one=$onehot(a); assign zeroone=$onehot0(a);
 // bits must inspect type, not evaluate the divide-by-zero expression.
 typedef int integer_t;
 assign shape=$bits(integer_t)+$bits(a/0);
 assign clogs=$clog2(0)+$clog2(1)+$clog2(2)*10+$clog2(3)*100+
              $clog2(4)*1000+$clog2(5)*10000;
endmodule
