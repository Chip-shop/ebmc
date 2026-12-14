module main(input wire clk, data);
  logic good;
  always_ff @(posedge clk) good <= data;
`ifndef OMIT_ASSUME
`ifdef REPEATED_GUARD
  guard: assume property (@(posedge clk) 1'b1 |-> (!good)[*1]);
`elsif TEMPORAL_GUARD
  guard: assume property (@(posedge clk) 1'b1 |-> !good);
`else
  guard: assume property (@(posedge clk) !good);
`endif
`endif
`ifdef UNSUPPORTED_ONLY
  `ifdef REPEATED_GUARD
  verdict: assert property (@(posedge clk) !good ##1 (!good)[*1]);
  `else
  verdict: assert property (@(posedge clk) !good ##1 !good);
  `endif
`else
  verdict: assert property (@(posedge clk) !good);
`endif
endmodule
