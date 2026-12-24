// ANSI direction/type inheritance; recursive lvalues, block scope, case and updates.
module blocking_control(input logic [3:0] a,b, input logic sel,
                       output logic [3:0] y, output logic [1:0] tag);
 always @* begin : outer
   logic [3:0] t;
   t=a;
   begin : inner
     logic [1:0] a;
     a=b[1:0];
     {t[3:2],t[1:0]}={a,b[3:2]};
   end
   t+=1; t++; t--; t^=4'b0101;
   if (sel) if (a[0]) t=b; else t=a;
   y=t;
   case (a[1:0])
     0: tag=2; 1,2: tag=1; default: tag=0;
   endcase
 end
endmodule
