// Exhaustive 3-bit arithmetic/logic, legal shifts including oversized shifts.
module integral_ops(input wire [2:0] a,b, output wire [5:0] product,
 output wire [2:0] sub,neg,inv,band,bor,bxor,bl,br,ar,choose,
 output wire [5:0] predicates, output wire [5:0] reductions,
 output wire [5:0] layout);
 assign product=a*b;
 assign sub=a-b; assign neg=-a; assign inv=~a;
 assign band=a&b; assign bor=a|b; assign bxor=a^b;
 assign bl=a<<b; assign br=a>>b; assign ar=$signed(a)>>>b;
 assign choose=(a!=0)?a:b;
 assign predicates={a<b,a<=b,a>b,a>=b,a==b,a!=b};
 assign reductions={&a,~&a,|a,~|a,^a,~^a};
 assign layout={a[0],a[2:1],{3{b[0]}}};
endmodule
