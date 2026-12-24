// valid=1,data=2 -> packed_out=3'b110. valid=0,data=1 -> 3'b001.
module typed_record(input logic valid, input logic [1:0] data,
                    output wire [2:0] packed_out);
  typedef enum logic {IDLE=1'b0, ACTIVE=1'b1} state_t;
  typedef struct packed { state_t state; logic [1:0] payload; } record_t;
  record_t value;
  always_comb begin
    if (valid) value.state = ACTIVE; else value.state = IDLE;
    value.payload = data;
  end
  assign packed_out = value;
endmodule
