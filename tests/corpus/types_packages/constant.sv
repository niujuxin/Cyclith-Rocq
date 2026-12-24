module constant_function #(parameter N=3)(input wire [1:0] a, output wire [2:0] y,
 output wire [31:0] width_value);
 function automatic integer ceil_half(input integer n);
   integer sum;
   sum=0;
   for(int i=0;i<n;i+=2) sum++;
   return sum;
 endfunction
 localparam W=ceil_half(N);
 function automatic logic [2:0] helper(input logic [1:0] x);
   logic [2:0] t;
   t={1'b0,x}+W;
   return t;
 endfunction
 assign y=helper(a); assign width_value=W;
endmodule
