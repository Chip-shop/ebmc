module main(input clk);
  // mirrors btor2-guarded-extra-constraint: the assumptions hold at frame 0
  // and dead-end at frame 1, so no infinite path exists
  reg initialized = 0;
  reg data;
  always @(posedge clk) begin initialized <= 1; data <= 1; end
  a1: assume property (initialized || !data);
  a2: assume property (!data);
  finite_bad: assert property (initialized);
endmodule
