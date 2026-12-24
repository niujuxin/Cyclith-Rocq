// Legal named/default pattern candidate; Icarus 11 parser limitation.
module aggregate_pattern(input logic a,output wire [2:0] y);
 typedef struct packed {logic valid;logic [1:0] data;} record_t;
 record_t r;
 assign r='{valid:a,default:'0};
 assign y=r;
endmodule
