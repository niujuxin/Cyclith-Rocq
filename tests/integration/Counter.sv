module Counter (
  input  logic       clk,
  input  logic       rst_n,
  input  logic       enable,
  output logic [3:0] q
);
  logic [3:0] state;
  always_ff @(posedge clk) begin
    automatic logic [3:0] next_state;
    if (!rst_n) begin
      next_state = 4'd0;
    end else if (enable) begin
      next_state = state + 4'd1;
    end else begin
      next_state = state;
    end
    state <= next_state;
  end
  assign q = state;
endmodule
