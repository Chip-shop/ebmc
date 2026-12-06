// A regular sequence assumption uses the functional monitor: one latch per
// sequence position, enforced as an invariant. Its next state is a function of
// the current sample, so it never restricts the design.
module main(input logic clk, input logic rst, input logic a, input logic b, input logic c);
  A: assume property (@(posedge clk) disable iff (rst) a[*2] ##1 c |=> b);
  // a, a, c without reset, then b is due
  p_due: assert property (@(posedge clk)
    (!rst && !$past(rst) && !$past(rst,2) && !$past(rst,3) && $past(c) && $past(a,2) && $past(a,3)) |-> b);
  // reset on the consequent sample cancels the obligation
  p_reset: assert property (@(posedge clk)
    (rst && !$past(rst) && !$past(rst,2) && !$past(rst,3) && $past(c) && $past(a,2) && $past(a,3)) |-> b);
  // a gap in the repetition: no obligation
  p_gap: assert property (@(posedge clk)
    (!rst && !$past(rst) && !$past(rst,2) && !$past(rst,3) && $past(c) && !$past(a,2) && $past(a,3)) |-> b);
endmodule
