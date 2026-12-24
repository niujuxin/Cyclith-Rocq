// Depth two: rejected full pushes/empty pops, simultaneous transfer allowed
// only when nonempty and nonfull. No fall-through/bypass at empty.
module tiny_fifo(input logic clk,rst,push,pop, input logic [1:0] d,
 output wire [1:0] q, output wire full,empty, output logic [1:0] count);
 logic [1:0] mem [0:1];
 logic rd,wr;
 wire put=push&&!full;
 wire get=pop&&!empty;
 assign full=count==2; assign empty=count==0; assign q=mem[rd];
 always_ff @(posedge clk)
   if(rst) begin count<=0;rd<=0;wr<=0;mem[0]<=0;mem[1]<=0;end
   else begin
     if(put) begin mem[wr]<=d;wr<=~wr;end
     if(get) rd<=~rd;
     case({put,get})
       2'b10:count<=count+1;
       2'b01:count<=count-1;
       default:;
     endcase
   end
endmodule
