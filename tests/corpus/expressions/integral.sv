// Width/sign defaults and distinct literal spellings; no X/Z conversion claim.
module integral_values(input logic [3:0] a, output wire [63:0] widths,
                       output wire [15:0] values, output wire defaults_ok);
  bit b; logic l; reg r; byte by; shortint sh; int i;
  longint lo; integer n; time t;
  assign widths = {$bits(b), $bits(l)};
  assign values = {4'('1), 4'('0), 4'(4'shF), 4'(4'b10_01)} ^ {12'b0,a};
  // Each comparison independently checks a type default, rather than truncating it.
  assign defaults_ok = $bits(r)==1 && $bits(by)==8 && $bits(sh)==16 &&
    $bits(i)==32 && $bits(lo)==64 && $bits(n)==32 && $bits(t)==64 &&
    byte'(-1)<0 && shortint'(-1)<0 && int'(-1)<0 && longint'(-1)<0 &&
    integer'(-1)<0 && time'(-1)>0 && bit'(-1)>0 && logic'(-1)>0 && reg'(-1)>0;
endmodule
