module conversions(input wire [7:0] a,b, output wire [7:0] narrow,
 output wire [8:0] wide, output wire signed [8:0] signed_ext,
 output wire [8:0] unsigned_ext, output wire [3:0] trunc,
 output wire signed [8:0] type_ext, output wire [2:0] logic_ops);
 typedef logic signed [8:0] signed9;
 assign narrow=a+b; assign wide=a+b;
 assign signed_ext=$signed(a); assign unsigned_ext=$unsigned($signed(a));
 assign trunc=4'(a); assign type_ext=signed9'($signed(a));
 assign logic_ops={!a,a&&b,a||b};
endmodule
