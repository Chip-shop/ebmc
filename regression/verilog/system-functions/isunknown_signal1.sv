module main(input clk);
  reg [3:0] r;
  always @(posedge clk) r <= 4'b1010;
  // $isunknown applied to a non-constant signal. This is not a constant
  // expression, and not true: r is x before the first clock edge.
  p0: assert property (@(posedge clk) $isunknown(r) == 1'b0);
endmodule
