// Reset edge clears both words/read register. addr=0,we=1,d=2 edge:
// sync_read=0 (old word), async_read=2 (new word); next we=0 edge sync_read=2.
module tiny_memory(input logic clk,rst,we,addr, input logic [1:0] d,
                   output logic [1:0] sync_read, output wire [1:0] async_read);
  logic [1:0] mem [0:1];
  assign async_read = mem[addr];
  always_ff @(posedge clk)
    if (rst) begin mem[0] <= 0; mem[1] <= 0; sync_read <= 0; end
    else begin
      sync_read <= mem[addr];
      if (we) mem[addr] <= d;
    end
endmodule
