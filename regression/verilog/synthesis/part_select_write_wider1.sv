// a part-select wider than its base writes the overlapping bits
module main(input clk, input signed [4:0] i);
  bit [3:0] a='0, b='0, c='0, d='0;
  bit [0:3] e='0, f='0;
  always @(posedge clk) begin
    a[i +: 8] <= 8'h80;
    b[i -: 8] <= 8'h80;
    c[i +: 8] <= 8'h12;
    d[i -: 8] <= 8'h12;
    e[i +: 8] <= 8'h80;
    f[i -: 8] <= 8'h80;
  end
  p_plus: assert property(@(posedge clk) i==-4 |=> a==4'h8);
  p_minus: assert property(@(posedge clk) i==3 |=> b==4'h8);
  p_plus_hi: assert property(@(posedge clk) i==2 |=> c==(($past(c) & 4'h3) | 4'h8));
  p_minus_hi: assert property(@(posedge clk) i==9 |=> d==(($past(d) & 4'h3) | 4'h8));
  p_asc_plus: assert property(@(posedge clk) i==0 |=> e==4'h8);
  p_asc_minus: assert property(@(posedge clk) i==7 |=> f==4'h8);
endmodule
