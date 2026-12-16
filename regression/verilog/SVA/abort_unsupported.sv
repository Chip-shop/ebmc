module main(input clk);

  reg [3:0] step;
  initial step = 0;
  always @(posedge clk) if(step != 15) step <= step + 1;

  // fixed antecedent, fixed-delay consequent: fails at 3
  delay_bad: assert property (disable iff (step == 5) step == 1 |-> ##2 step == 4);
  delay_disabled: assert property (disable iff (step == 3) step == 1 |-> ##2 step == 4);

  // variable-length antecedent, one-sample consequent: fails at 5
  repeat_bad: assert property (disable iff (step == 9)
    step == 1 ##1 (step != 0) [*0:$] ##1 step == 4 |=> step == 6);
  repeat_disabled: assert property (disable iff (step == 5)
    step == 1 ##1 (step != 0) [*0:$] ##1 step == 4 |=> step == 6);

  // The consequent fails at 0 already, before the disable at 1.
  early: assert property (disable iff (step == 1) step == 0 |-> step == 5 ##1 1);

  // On a lasso, the frames of an abort window are not in path order.
  live: assert property (disable iff (step == 3) step == 1 |-> s_eventually step == 0);

  plain: assert property (step <= 15);

endmodule
