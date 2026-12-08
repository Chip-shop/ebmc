// one model, goals that need different assignments
module iso(input clk, input [3:0] in);
  reg [3:0] x = 4'd0;
  always @(posedge clk) x <= x + in;
  p_three: assert property (@(posedge clk) x != 4'd3); // refuted
  p_wrap: assert property (@(posedge clk) x <= 4'd15); // holds
  p_nine: assert property (@(posedge clk) x != 4'd9); // refuted
endmodule
