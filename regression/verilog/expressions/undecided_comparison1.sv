// The x/z that two-valued storage has lost may decide these comparisons.
module main(input clk, input logic [1:0] in, input bit [1:0] two_state);
  logic [1:0] q = 2'bxx;
  logic s = 1'bx;
  logic [1:0] known = 0;
  always_ff @(posedge clk) known <= known + two_state;
  wire is_x = q === 2'bxx;

  i_eq: assert property (@(posedge clk) q !== 2'bxx);
  i_ne: assert property (@(posedge clk) (q === 2'b1z) == 0);
  i_wild: assert property (@(posedge clk) (2'bx1 ==? q) !== 1'b1);
  i_bits: assert property (@(posedge clk) $countbits(in, 'x, 'z) == 0);
  // the lost bit is neither 0 nor 1, matches both, and counts as neither
  i_binary: assert property (@(posedge clk) (s === 0) || (s === 1));
  i_both: assert property (@(posedge clk) !(1'b0 ==? s) || !(1'b1 ==? s));
  i_inside: assert property (@(posedge clk)
    !(1'b0 inside {s}) || !(1'b1 inside {s}));
  i_count: assert property (@(posedge clk)
    $countbits(s, '0) + $countbits(s, '1) == 1);
  r_wire: assert property (@(posedge clk) !is_x);

  // exact: a known bit differs, or there are no x/z
  p_known: assert property (@(posedge clk) two_state !== 2'b1x);
  p_pattern: assert property (@(posedge clk) (in ==? 2'b1x) == in[1]);
  p_literal: assert property (@(posedge clk) (2'b1x === 2'b1x) && 2'b1z !== 2'b1x);
  p_count: assert property (@(posedge clk) $countbits(two_state, 'x, 'z) == 0);
  p_same: assert property (@(posedge clk) in === in);
  p_bits: assert property (@(posedge clk) in === {in[1], in[0]});
  p_register: assert property (@(posedge clk) $countbits(known, '0, '1) == 2);
endmodule
