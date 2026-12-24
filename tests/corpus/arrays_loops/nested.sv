module nested_loops(input logic [3:0] a, input logic [1:0] n,
 output logic [3:0] y, output logic [3:0] total);
 logic cells [0:1][0:1];
 always @* begin
   for(int i=0;i<2;i++) for(int j=0;j<2;j++) cells[i][j]=a[2*i+j];
   y=0;
   foreach(cells[i,j]) y[2*i+j]=cells[i][j];
   total=0;
   repeat(n) total+=1;
   for(int k=0;k<n;k++) total+=1;
 end
endmodule
