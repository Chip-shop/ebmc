// 1800-2017 11.12: the body of a let is expanded where the let is used, and
// takes part in the determination of the width and the signedness there.
package some_package;
  let package_let = ~2'd2;
endpackage

module main(
  input clk,
  input q,
  input [1:0] a,
  input signed [1:0] s,
  input [4:0] k);

  let not_a = ~a;
  let not_q = ~q;
  let nested = not_a;
  let minus = -not_a;
  let is_signed = 4'sd0 | s;
  let ones = '1;

  wire [7:0] assigned = not_a;
  parameter one_bit = ones;
  parameter [7:0] eight_bits = ones;

  body: assert property (@(posedge clk) (not_a | 8'd0) == {6'h3f, ~a});
  scalar: assert property (@(posedge clk) (not_q | 8'd0) == {7'h7f, !q});
  let_in_let: assert property (@(posedge clk) (nested | 8'd0) == {6'h3f, ~a});
  in_expression:
    assert property (@(posedge clk) (minus | 8'd0) == -{6'h3f, ~a});
  signedness:
    assert property (@(posedge clk) (is_signed | k) == ({3'd0, s} | k));
  unsized: assert property (@(posedge clk) (ones | 8'd0) == 8'hff);
  assignment: assert property (@(posedge clk) assigned == {6'h3f, ~a});
  parameters: assert property (@(posedge clk)
    (one_bit | 8'd0) == 8'h01 && eight_bits == 8'hff);
  in_package: assert property (@(posedge clk)
    (some_package::package_let | 8'd0) == 8'hfd);

  // self-determined
  concatenation: assert property (@(posedge clk) {6'd0, not_a} == {6'd0, ~a});
  bits: assert property (@(posedge clk) $bits(not_a) == 2);

endmodule
