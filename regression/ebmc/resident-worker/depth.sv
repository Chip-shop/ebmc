// a 2-bit counter that the assumption stops before 2: refuted at bound 1,
// no path of length 2
module depth(input clk);
  reg [1:0] x = 2'd0;
  always @(posedge clk) x <= x + 2'd1;
  a_x_ne_2: assume property (@(posedge clk) x != 2'd2);
  p_x_eq_0: assert property (@(posedge clk) x == 2'd0);
endmodule
