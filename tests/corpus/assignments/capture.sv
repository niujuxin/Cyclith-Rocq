// Blocking selector update cannot retarget earlier NBA. Private temporary
// initialized on every enabled path; disjoint concat then ordered overlap.
module captured_targets(input logic clk,rst,en, input logic [3:0] d,
 output logic [3:0] q, output logic [1:0] r);
 logic index;
 logic [1:0] temp;
 always @(posedge clk) begin
   if(rst) begin q<=0; r<=0; end
   else if(en) begin
     index=0;
     q[index]<=d[0];
     index=1;
     q[index]<=d[1];
     {q[3],q[2]} <= d[3:2];
     q[2:1] <= d[1:0];
     temp=d[1:0]+2'd1;
     r<=temp;
   end
 end
endmodule
