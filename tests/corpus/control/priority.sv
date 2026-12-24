// a=1,b=2: sel=0 -> y=1; sel=1 -> y=2 (later blocking write).
module comb_priority(input logic sel, input logic [1:0] a,b,
                     output logic [1:0] y);
  always_comb begin
    y = a;
    if (sel) y = b;
    else ;
  end
endmodule
