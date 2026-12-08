// live parity with the command line: MiniSAT and Yices, two depths
module parity(input clk, input [7:0] in);
  reg [7:0] x = 8'd0;
  always @(posedge clk) x <= x + in;
  a_small: assume property (@(posedge clk) in <= 8'd1);
  p_low: assert property (@(posedge clk) x <= 8'd3); // fails at depth 4
  p_two: assert property (@(posedge clk) x != 8'd2); // fails at depth 2
endmodule
