// 1800-2017 11.4.11: if the condition is x or z, the branches are combined
// bit by bit. Bits that are the same in both are retained, others are x.
module main(input clk, input bit p, q, input bit [1:0] a,
            input bit signed [1:0] s);

  typedef enum logic { OFF, ON } switcht;
  switcht x;
  assign x = switcht'(q);

  scalar: assert property (@(posedge clk) (1'bx ? q : q) === q);
  scalar_z: assert property (@(posedge clk) (1'bz ? q : q) === q);
  scalar_x: assert property (@(posedge clk)
    (1'bx ? q : p) === (q == p ? q : 1'bx));
  comparison: assert property (@(posedge clk)
    (1'bx ? a == 1 : a == 1) === (a == 1));
  scalar_enum: assert property (@(posedge clk) (1'bx ? x : x) === q);
  vector: assert property (@(posedge clk) (1'bx ? a : a) === a);
  vector_x: assert property (@(posedge clk)
    (1'bx ? {q, 1'b0} : {q, 1'b1}) === {q, 1'bx});

  // one known 1 makes the condition true
  some_one: assert property (@(posedge clk) (2'b1x ? q : p) === q);

  // the branches are context-determined
  scalar_context: assert property (@(posedge clk)
    ((1'bx ? ~q : ~q) | 8'd0) === {7'h7f, !q});
  vector_context: assert property (@(posedge clk)
    ((1'bx ? ~a : ~a) | 8'd0) === {6'h3f, ~a});
  signed_context: assert property (@(posedge clk)
    ((1'bx ? s : s) | 4'd0) === {2'd0, s});
  unbased_literal: assert property (@(posedge clk)
    ((q ? '1 : 1'bx) | 8'd0) === (q ? 8'hff : 8'b0000000x));
  based_literal: assert property (@(posedge clk)
    ((q ? 'sbx : 32'bz) | 40'd0) === (q ? 40'bx : {8'd0, 32'bx}));

endmodule
