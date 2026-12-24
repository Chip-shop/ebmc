module main(input clk);

  reg [1:0] c = 0;
  always_ff @(posedge clk) c <= c + 1;

  // The trace loops. A match that begins before the end of the loop
  // continues at the beginning of the loop.
  a0: assert property (@(posedge clk) s_eventually strong(c == 3 ##2 c == 1));
  a1: assert property (@(posedge clk) s_eventually (c == 3 |-> strong(##5 c == 0)));
  a2: assert property (@(posedge clk) 1 s_until strong(c == 2 ##[1:6] c == 1));
  a3: assert property (@(posedge clk) s_eventually strong(c == 3 ##2 c == 2));

endmodule
