module main(input clk, input a, b, c);

  // negating an iff of two temporal properties
  a0: assert property (@(posedge clk) (weak(a ##1 b) iff c) iff (c iff weak(a ##1 b)));
  a1: assert property (@(posedge clk) (weak(a ##1 b) iff c) iff c);

endmodule
