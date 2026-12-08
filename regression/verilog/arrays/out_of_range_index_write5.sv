module main(input clk, input [2:0] i, input [7:0] d);

  // 1800-2017 7.4.6: an out-of-range packed write is a no-op
  bit [2:0][7:0] p = {8'd7, 8'd6, 8'd5};
  always @(posedge clk) if(i >= 3) p[i] <= d;

  p_keep: assert property (@(posedge clk) p == {8'd7, 8'd6, 8'd5});

endmodule
