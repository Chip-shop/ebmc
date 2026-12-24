module main(input clk, input a, b);

  // The operands of intersect match over the same cycles. ##[*] a, which is
  // still open at the bound, does not match together with the one-cycle
  // sequence b.
  a0: assert property (@(posedge clk) strong((##[*] a) intersect b));
  a1: assert property (@(posedge clk) strong((##[*] a) intersect (##[*] b)));

endmodule
