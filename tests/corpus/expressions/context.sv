// Context-determined widths in continuous assignments. a=3,b=1: narrow=0,wide=4.
module context_width(input wire [1:0] a,b, output wire [1:0] narrow,
                     output wire [2:0] wide);
  assign narrow = a+b;
  assign wide = a+b;
endmodule
