module main(input clk);

  reg r = 0;
  always_ff @(posedge clk) r <= !r;

  // there is no translation for the bounded, weak operator
  p0: assert property (@(posedge clk) eventually [0:1] r);
  p1: assert property (@(posedge clk) s_eventually r);

endmodule
