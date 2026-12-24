// Package comes first, then independently configured generated stateful children.
module configured_lane #(parameter int BIAS=0)
 (input logic clk,rst,en, input tiny_constants::word_t a,
  output tiny_constants::word_t q);
 tiny_constants::word_t next_value;
 assign next_value=tiny_constants::transform(a)+BIAS;
 always_ff @(posedge clk)
   if(rst) q<=0; else if(en) q<=next_value;
endmodule
module combined_core(input wire clk,rst,en, input wire [3:0] a,
 output wire [3:0] q);
 for(genvar i=0;i<2;i++) begin : lanes
   configured_lane #(.BIAS(i)) child(.clk,.rst,.en,.a(a[2*i+:2]),.q(q[2*i+:2]));
 end
endmodule
