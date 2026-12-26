// Before the first clock ticks, the previous value is the default sampled
// value (1800-2017 16.9.3). The current value of a variable may have x/z,
// although storage has lost it, so x to x must not be proved to be a change.
module main(input clk);
  logic x = 1'bx, z = 1'bz, one, zero, same = 1;
  bit first = 1;

  initial begin
    one = 1;
    zero = 0;
  end

  always_ff @(posedge clk) first <= 0;

  // x to x, z to z
  r_changed_xx: assert property (@(posedge clk) first |-> $changed(x));
  r_stable_xx: assert property (@(posedge clk) first |-> !$stable(x));
  r_edge_xx: assert property (@(posedge clk) first |-> $rose(x) || $fell(x));
  r_changed_zz: assert property (@(posedge clk) first |-> $changed(z));
  r_stable_zz: assert property (@(posedge clk) first |-> !$stable(z));
  r_edge_zz: assert property (@(posedge clk) first |-> $rose(z) || $fell(z));
  p_consistent: assert property (@(posedge clk) $changed(x) == !$stable(x));

  // x to 1, x to 0
  p_changed_x1: assert property (@(posedge clk) first |-> $changed(one));
  r_stable_x1: assert property (@(posedge clk) first |-> $stable(one));
  p_rose_x1: assert property (@(posedge clk) first |-> $rose(one));
  p_fell_x1: assert property (@(posedge clk) !$fell(one));
  p_changed_x0: assert property (@(posedge clk) first |-> $changed(zero));
  p_rose_x0: assert property (@(posedge clk) !$rose(zero));
  p_fell_x0: assert property (@(posedge clk) first |-> $fell(zero));

  // 1 to 1
  p_stable_11: assert property (@(posedge clk) $stable(same));
endmodule
