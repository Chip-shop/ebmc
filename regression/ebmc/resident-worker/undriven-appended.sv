// u has no driver: with --undriven const it keeps its initial value
module undriven(input clk);
  wire [3:0] u;
  reg [3:0] q = 4'd0;
  always @(posedge clk) q <= u;
  p_q: assert property (@(posedge clk) q == 4'd0);
  p_stable: assert property (@(posedge clk) ##1 u == $past(u));
endmodule
