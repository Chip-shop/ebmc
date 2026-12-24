module main(input clk, input [3:0] a);

  struct packed { logic [1:0] x, y; } s;
  assign s = a;

  reg started = 0;
  always_ff @(posedge clk) started <= 1;

  // The reset is any nonzero value of s, not only those with bit 0 set.
  p0: assert property (@(posedge clk) started || a[0]);
  p1: assert property (@(posedge clk) started || a != 0);

endmodule
