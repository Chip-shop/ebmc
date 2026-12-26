// Before the first clock ticks, sampled value functions use the declared
// initial value, or 0 for two-state and x for four-state variables
// (1800-2017 16.5.1, 16.9.3).
module main(input clk, input logic en, input logic [3:0] d);
  logic [3:0] declared = 5, assigned, q;
  bit [3:0] two_state;
  bit [1:0] cycle = 0;
  bit [3:0] counter = 0;
  logic one = 1;
  logic [3:0] partial = 4'b1x0z, copied = partial, before_write;

  initial begin
    assigned = 5;
    two_state = 5;
  end

  always_ff @(posedge clk) begin
    if(cycle != 3) cycle <= cycle + 1;
    if(en) q <= d;
    counter = counter + 1;
    before_write = $past(counter);
  end

  p_declared: assert property (@(posedge clk) cycle < 2 |-> $past(declared, 2) == 5);
  r_declared: assert property (@(posedge clk) cycle == 0 |-> $past(declared) == 0);
  r_assigned_0: assert property (@(posedge clk) cycle == 0 |-> $past(assigned) == 0);
  r_assigned_5: assert property (@(posedge clk) cycle == 0 |-> $past(assigned) == 5);
  p_two_state: assert property (@(posedge clk) cycle == 0 |-> $past(~two_state) == 15);
  p_stable: assert property (@(posedge clk) $stable(one) && !$rose(one));
  p_no_match: assert property (@(posedge clk) $past(en) |-> q == $past(d));
  p_partial: assert property (@(posedge clk) cycle == 0 |->
    $past(partial) === 4'b1x0z && $past(partial[3:2]) === 2'b1x);
  p_partial_neg: assert property (@(posedge clk) cycle == 0 |->
    $past(partial) !== 4'bxxxx && $past(q) === 4'bxxxx);
  i_partial_x: assert property (@(posedge clk) cycle == 0 |->
    $past(partial) === 4'bxxxx);
  i_partial: assert property (@(posedge clk) cycle == 0 |->
    $past(partial) !== 4'b1x0z);
  i_copied: assert property (@(posedge clk) cycle == 0 |->
    $past(copied) !== 4'b1x0z);
  p_nested: assert property (@(posedge clk) cycle == 0 |->
    $past($past(declared)) == 5 && $past($stable(declared)));
  p_blocking: assert property (@(posedge clk) cycle != 0 |->
    before_write == $past(counter, 2));
  p_later: assert property (@(posedge clk) 1 |=> $past(assigned) == 5);
endmodule
