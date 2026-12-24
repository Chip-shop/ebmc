module main(input clk, input a, b);

  // a ##[2:$] b may still match after the bound: 1800-2017 16.9.2.
  // Within the bound neither the assertion fails nor does the assumption
  // rule out any trace.
  assume property (@(posedge clk) ##[2:$] b);
  a0: assert property (@(posedge clk) a |-> strong(##[2:$] b));
  a1: assert property (@(posedge clk) !a);
  c0: cover property (@(posedge clk) a);

endmodule
