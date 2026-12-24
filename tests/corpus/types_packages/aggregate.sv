// Nested packed records/arrays, explicit field writes, integral size cast.
module aggregate_layout(input logic [3:0] a, output wire [4:0] y,
 output wire [31:0] bits_count);
 typedef struct packed {logic [1:0] hi,lo;} pair_t;
 typedef struct packed {logic valid; pair_t payload;} record_t;
 record_t r;
 always_comb begin
   r='0;
   r.valid=|a;
   r.payload.hi=a[3:2];
   r.payload.lo=a[1:0];
 end
 assign y=5'(r); assign bits_count=$bits(record_t);
endmodule
