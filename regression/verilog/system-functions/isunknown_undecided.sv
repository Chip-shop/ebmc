// $isunknown (1800-2017 20.9) of values that two-valued storage cannot
// decide. u_*: UNSUPPORTED in a property. r_*: a free value in RTL.
// p_*: exact for two-state types and constants.
module main(input clk, input [3:0] a, input bit [3:0] b);
  typedef struct packed { logic [1:0] l; bit [1:0] b; } s_t;
  function automatic logic fu(input logic [3:0] v); fu = $isunknown(v); endfunction
  logic [3:0] q;
  s_t s;
  struct packed { bit [1:0] l, b; } two_state;
  always_ff @(posedge clk) q <= a;
  always_ff @(posedge clk) s <= a;
  always_ff @(posedge clk) two_state <= a;
  wire x = $isunknown(q), two = $isunknown(b);
  let alias_q = q;
  localparam logic [4:0] P = 5'd22;
  localparam logic [3:0] T [0:3] = '{4'd1, 4'd2, 4'd3, 4'd4};
  int n;

  u_var:     assert property (@(posedge clk) !$isunknown(q));
  u_not:     assert property (@(posedge clk) $isunknown(q));
  u_bit:     assert property (@(posedge clk) !$isunknown(q[0]));
  u_expr:    assert property (@(posedge clk) !$isunknown({b, q + 4'd1}));
  u_field:   assert property (@(posedge clk) !$isunknown(s.l));
  // the struct is four-state as a whole (1800-2017 7.2.1)
  u_two_state_field: assert property (@(posedge clk) !$isunknown(s.b));
  u_let:     assert property (@(posedge clk) !$isunknown(alias_q));
  u_fun:     assert property (@(posedge clk) !fu(q));
  u_past:    assert property (@(posedge clk) !$isunknown($past(q)));
  u_disable: assert property (@(posedge clk) disable iff ($isunknown(q)) 1);
  // operators that give x for known operands
  u_div:     assert property (@(posedge clk) !$isunknown(b / b));
  u_power:   assert property (@(posedge clk) !$isunknown(b ** n));
  u_range:   assert property (@(posedge clk) !$isunknown(P[b]));
  u_index:   assert property (@(posedge clk) !$isunknown(T[q[1:0]]));
  r_net:     assert property (@(posedge clk) !x);
  r_net_not: assert property (@(posedge clk) x);

  p_two:     assert property (@(posedge clk) !$isunknown(b) && !two);
  p_field:   assert property (@(posedge clk) !$isunknown(two_state.b));
  p_cast:    assert property (@(posedge clk) !$isunknown(int'(q)));
  p_eq:      assert property (@(posedge clk) !$isunknown(q === 4'bx));
  p_literal: assert property (@(posedge clk) $isunknown(4'b1x0z) && !$isunknown(4'd9));
  p_div:     assert property (@(posedge clk) !$isunknown(b / 4'd3) && !$isunknown(2 ** n));
  p_index:   assert property (@(posedge clk) !$isunknown(T[b[1:0]]) && !$isunknown(P[2]));
endmodule
