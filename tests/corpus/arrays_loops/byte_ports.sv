// Two explicit ports with source-ordered B priority, independent byte enables.
module byte_ports(input logic clk,rst,wa,wb,aa,ab,ra,rb,
 input logic [1:0] maska,maskb, input logic [3:0] da,db,
 output wire [3:0] qa,qb);
 logic [3:0] mem [0:1];
 assign qa=mem[ra]; assign qb=mem[rb];
 always_ff @(posedge clk)
   if(rst) begin mem[0]<=0; mem[1]<=0; end
   else begin
     for(int i=0;i<2;i++) begin
       if(wa && maska[i]) mem[aa][2*i+:2]<=da[2*i+:2];
       if(wb && maskb[i]) mem[ab][2*i+:2]<=db[2*i+:2];
     end
   end
endmodule
