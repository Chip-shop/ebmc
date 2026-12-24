// 1800-2017 Table 11-21: the operands of ~, &, |, ^ and ~^ are
// context-determined. A scalar is extended before the operation.
module main(input clk, input p, q, c, input [7:0] a);

  function automatic [7:0] f(input x);
    return ~x;
  endfunction

  typedef enum logic { OFF, ON } switcht;
  switcht x;
  assign x = q ? ON : OFF;

  wire [7:0] n = ~q;
  bit [7:0] m;
  always_comb begin
    m = 8'h0f;
    m &= ~q;
  end

  not_or: assert property (@(posedge clk) (~q | 8'd0) == {7'h7f, !q});
  not_and: assert property (@(posedge clk) (~q & 8'd2) == 8'd2);
  not_plus: assert property (@(posedge clk) ~q + 8'd0 == {7'h7f, !q});
  not_equal: assert property (@(posedge clk) ~q == {7'h7f, !q});
  not_compare:
    assert property (@(posedge clk) (~(a == 3) | 8'd0) == {7'h7f, a != 3});
  not_enum: assert property (@(posedge clk) (~x | 8'd0) == {7'h7f, !q});
  not_assign: assert property (@(posedge clk) n == {7'h7f, !q});
  not_compound: assert property (@(posedge clk) m == {7'h07, !q});
  not_return: assert property (@(posedge clk) f(q) == {7'h7f, !q});

  // the other bitwise operators on scalars
  xnor_or:
    assert property (@(posedge clk) ((p ~^ q) | 8'd0) == {7'h7f, p == q});
  nested_and:
    assert property (@(posedge clk) ((~p & ~q) | 8'd0) == {7'h7f, !p && !q});
  nested_or:
    assert property (@(posedge clk) ((~p | q) | 8'd0) == {7'h7f, !p || q});
  nested_xor:
    assert property (@(posedge clk) ((~p ^ q) | 8'd0) == {7'h7f, p == q});

  // below operators that turn scalars into vectors
  minus: assert property (@(posedge clk) -(~q) + 8'd0 == (q ? 8'd2 : 8'd1));
  plus: assert property (@(posedge clk)
    ((~p + ~q) | 8'd0) == {7'h7f, !p} + {7'h7f, !q});
  shift:
    assert property (@(posedge clk) ((~q << 1) | 8'd0) == {6'h3f, !q, 1'b0});
  conditional: assert property (@(posedge clk)
    ((c ? ~q : p) | 8'd0) == (c ? {7'h7f, !q} : {7'd0, p}));

  // one-bit contexts, and logical operators, which are not extended
  one_bit: assert property (@(posedge clk) (~q | p) == (!q || p));
  concatenation: assert property (@(posedge clk) {7'd0, ~q} == {7'd0, !q});
  logical_not: assert property (@(posedge clk) (!q | 8'd0) == {7'd0, !q});
  logical_equal:
    assert property (@(posedge clk) ((p == q) | 8'd0) == {7'd0, p == q});

endmodule
