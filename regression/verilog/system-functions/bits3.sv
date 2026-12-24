// The integer returned by a system function is a 32-bit signed vector as an
// operand (1800-2017 6.11).
module main(input clk, input [1:0] a);

  wire [7:0] y = ~$bits(a);
  wire [39:0] z = $signed(~$bits(a));

  assigned: assert property (@(posedge clk) y == 8'hfd);
  signed_function: assert property (@(posedge clk) z == 40'hff_ffff_fffd);
  unsigned_function:
    assert property (@(posedge clk) $unsigned(~$bits(a)) + 40'd0 == 40'hffff_fffd);
  call_only: assert property (@(posedge clk)
    $signed($bits(a)) == 2 && signed'($bits(a)) == 2);
  condition: assert property (@(posedge clk) ~$bits(a));
  negated: assert property (@(posedge clk) !(~$bits(a)) == 0);
  other_function: assert property (@(posedge clk) {~$clog2(4)} == 32'hffff_fffd);

endmodule
