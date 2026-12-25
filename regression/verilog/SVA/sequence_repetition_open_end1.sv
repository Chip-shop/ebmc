module main(input clk, input a, b);

  // The match of a[*2:$] is still open at the bound.
  a0: assert property (@(posedge clk) a[*2:$] |-> $past(a));
  a1: assert property (@(posedge clk) a[*2:$] |-> b);
  a2: assert property (@(posedge clk) a |-> strong(a[*2:$] ##1 b));

endmodule
