module main(input clk, en, input [2:0] d);
  logic [2:0] r;
  always_ff @(posedge clk) r <= d;

  wire upper = $signed({1'b0, r[2:0]}) < $signed(5'h08);
  // Only the selected bits are binary. Resolve this guard via its mask.
  wire [3:0] padded = {1'bx, d};
  wire lower = $signed({1'b0, padded[2:0]}) >= $signed(1'h0);
  wire a = upper ? r[0] : 1'bx;
  wire b = lower ? r[0] : 1'bx;
  wire flush = a | b;
  wire skip = (r > 3'd7) ? 1'bx : r[0];
  same: assert property (@(posedge clk) disable iff (flush) 1 |-> !d[0]);
  later: assert property (@(posedge clk) disable iff (flush) 1 |=> !r[0]);
  fail_later: assert property (@(posedge clk) disable iff (skip) 1 |=> r[0]);

  // At seven the second arm really is reachable.
  wire in_range = r < 3'd7;
  wire maybe = in_range ? r[0] : 1'bx;
  boundary: assert property (@(posedge clk) r == 7 |-> maybe);

  // The relation itself must be unknown when an operand contains X or Z.
  wire [2:0] p = en ? r : 3'bxxx;
  wire ok = $signed({1'b0, p}) < $signed(5'd8);
  wire [2:0] z = en ? r : 3'bzzz;
  wire low = $signed({1'b0, z}) >= $signed(1'b0);
  known: assert property (@(posedge clk) en |-> ok && low);
  unknown_x: assert property (@(posedge clk) !en |-> ok);
  unknown_z: assert property (@(posedge clk) !en |-> low);
endmodule
