// a counter with a reset; with --reset rst, the counter starts at 0
module counter(input clk, input rst, input en);
  reg [2:0] c;
  always @(posedge clk) if(rst) c <= 0; else if(en) c <= c + 1;
  p_small: assert property (@(posedge clk) c != 3'd5);
  p_bounded: assert property (@(posedge clk) c <= 3'd7);
endmodule
