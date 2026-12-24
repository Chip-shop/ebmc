module main(input clk, input x, y);

  parameter EN = 1;

  reg [1:0] r = 0;

  // The constant operand negates the result.
  always_ff @(posedge clk) r[1] <= x ^ y ^ (EN == 1);

  p0: assert property (@(posedge clk) x == y |=> r[1]);
  p1: assert property (@(posedge clk) x == y |=> !r[1]);

endmodule
