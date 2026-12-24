// 1800-2017 11.8.1, 11.8.2: an expression is unsigned if any operand is.
// All its operands are then zero-extended, including those of nested signed
// expressions. The left-hand side of an assignment only provides the width.
module main(
  input clk,
  input [1:0] a,
  input signed [1:0] s,
  input [4:0] k,
  input c);

  // the signed expression is an operand of an unsigned one
  nested: assert property (@(posedge clk) ((4'sd0 | s) | k) == ({3'd0, s} | k));
  nested_twice: assert property (@(posedge clk)
    (((3'sd0 | s) | 4'sd0) | k) == ({3'd0, s} | k));
  nested_minus:
    assert property (@(posedge clk) (4'sd0 - s) + k == k - {3'd0, s});
  nested_conditional: assert property (@(posedge clk)
    ((c ? s : 4'sd1) | k) == ((c ? {3'd0, s} : 5'd1) | k));
  nested_shift: assert property (@(posedge clk)
    ((4'sd0 | s) >>> 1 | k) == ({4'd0, s[1]} | k));
  nested_compare: assert property (@(posedge clk)
    ((4'sd0 | s) == k) == ({3'd0, s} == k));

  // these remain signed
  all_signed: assert property (@(posedge clk)
    ((4'sd0 | s) | 6'sd0) == $signed({{4{s[1]}}, s}));
  self_determined: assert property (@(posedge clk)
    ($signed(4'sd0 | s) | k) == ({1'b0, {2{s[1]}}, s} | k));

  // an unsigned right-hand side with a signed left-hand side
  wire signed [7:0] quotient = (~a) / 3'd3;
  wire signed [7:0] remainder = (~a) % 3'd3;
  wire signed [7:0] shift = (~a) >>> 1;
  bit signed [7:0] compound;
  always_comb begin
    compound = 8'hf0;
    compound /= 3'd3;
  end
  function automatic signed [7:0] f(input [1:0] x);
    return (~x) / 3'd3;
  endfunction

  signed_lhs_div:
    assert property (@(posedge clk) quotient == {6'h3f, ~a} / 8'd3);
  signed_lhs_mod:
    assert property (@(posedge clk) remainder == {6'h3f, ~a} % 8'd3);
  signed_lhs_shift:
    assert property (@(posedge clk) shift == {7'h3f, ~a[1]});
  signed_lhs_compound: assert property (@(posedge clk) compound == 8'd80);
  signed_return:
    assert property (@(posedge clk) f(a) == {6'h3f, ~a} / 8'd3);
  signed_cast: assert property (@(posedge clk)
    byte'((~a) / 3'd3) == {6'h3f, ~a} / 8'd3);

  // a signed right-hand side with an unsigned left-hand side
  wire [7:0] unsigned_lhs = s / 3'sd1;
  signed_rhs:
    assert property (@(posedge clk) unsigned_lhs == {{6{s[1]}}, s});

  // integers
  integer_result:
    assert property (@(posedge clk) -(~$bits(a)) + 40'd0 == 40'd3);

endmodule
