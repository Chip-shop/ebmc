module main(input clk, a, b);
  bit q, en;
`ifdef WAVE
  always_ff @(posedge clk) en <= a;
  always @(posedge (clk & en)) q <= b;
`elsif ARMS
  always @(posedge clk or posedge a or posedge b)
    if (a) q <= 0; else if (b) q <= 1; else q <= !q;
`elsif WAIT
  initial repeat (2) @(posedge clk) q = 1;
`elsif SVA
  p: assert property (@(posedge clk) a |=> @(posedge b) q);
`else
  always @(a) q = b;
`endif
endmodule
