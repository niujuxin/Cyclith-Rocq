module duplicate_field(output wire y);
 typedef struct packed {logic a;logic a;} invalid_t;
 assign y=0;
endmodule
