// An undecided assumption is not made: refutations are inconclusive, but
// proofs hold.
module main(input clk, input [3:0] a);
  assume property (@(posedge clk) !$isunknown(a));
  p0: assert property (@(posedge clk) a <= 15);
  p1: assert property (@(posedge clk) a <= 14);
endmodule
