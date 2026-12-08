module main(input clk, input [1:0] i);

  // 1800-2017 11.5.1: an out-of-range bit-select write is a no-op
  reg [9:8] v = 2'b00;
  always @(posedge clk) v[i] <= 1'b1;

  p_keep: assert property (@(posedge clk) v == 2'b00);

endmodule
