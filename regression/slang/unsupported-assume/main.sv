module main(input wire clk, data);
  logic good;
  always_ff @(posedge clk) good <= data;
`ifndef OMIT_ASSUME
  guard: assume property (@(posedge clk) !good);
`endif
`ifdef UNSUPPORTED_ONLY
  verdict: assert property (@(posedge clk) !good ##1 !good);
`else
  verdict: assert property (@(posedge clk) !good);
`endif
endmodule
