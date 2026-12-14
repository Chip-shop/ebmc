module main(input wire clk, data);
  logic good;
  always_ff @(posedge clk) good <= data;
`ifndef OMIT_ASSUME
`ifdef TEMPORAL_GUARD
  guard: assume property (@(posedge clk) 1'b1 |-> !good);
`else
  guard: assume property (@(posedge clk) !good);
`endif
`endif
`ifdef UNSUPPORTED_ONLY
  verdict: assert property (@(posedge clk) !good ##1 !good);
`else
  verdict: assert property (@(posedge clk) !good);
`endif
endmodule
