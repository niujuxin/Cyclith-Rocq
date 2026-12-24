module array_shapes(input wire [0:1][2:0] a, output wire [5:0] y,
 output wire [31:0] dims,unpacked_dims,bits_count,
 output wire signed [31:0] size1,left1,right1,high1,low1,inc1,left2,right2,inc2);
 wire [1:0] cells [2:1];
 assign cells[2]=a[0][1:0]; assign cells[1]=a[1][1:0];
 assign y=a;
 assign dims=$dimensions(cells); assign unpacked_dims=$unpacked_dimensions(cells);
 assign bits_count=$bits(a); assign size1=$size(a,1);
 assign left1=$left(a,1); assign right1=$right(a,1);
 assign high1=$high(a,1); assign low1=$low(a,1); assign inc1=$increment(a,1);
 assign left2=$left(a,2); assign right2=$right(a,2); assign inc2=$increment(a,2);
endmodule
