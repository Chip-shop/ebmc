module main(input clk);

  reg [2:0] t = 0;

  always_ff @(posedge clk)
    t <= t + 1;

  default clocking @(posedge clk); endclocking

  // 1800-2017 16.9.2.1, with sequences that admit an empty match

  // both operands
  p0: assert property (
    t == 0 |-> ((t == 0)[*0:1] ##1 (t == 5)[*0:1]) ##1 t == 1);
  p1: assert property (
    t == 0 |-> ((t == 5)[*0:1] ##2 (t == 5)[*0:1]) ##1 t == 1);
  p2: assert property (
    t == 0 |-> ((t == 5)[*0:1] ##2 (t == 5)[*0:1]) ##1 t == 0); // fails

  // ranges
  p3: assert property (t == 0 |-> (t == 5)[*0:1] ##[2:3] t == 1);
  p4: assert property (t == 0 |-> (t == 5)[*0:1] ##[*] t == 2);
  p5: assert property (t == 0 |-> (t == 0 ##[1:2] (t == 5)[*0:1]) ##1 t == 1);

  // and, within, first_match, repetition
  p6: assert property (t == 0 |-> ((t == 5)[*0:1] and t == 0) ##1 t == 1);
  p7: assert property (t == 0 |-> (t == 5)[*0:1] within t == 0);
  p8: assert property (
    t == 0 |-> first_match((t == 0)[*0:1]) ##1 t == 1); // fails
  p9: assert property (t == 0 |-> ((t == 0)[*0:1])[*2] ##1 t == 1);

  // antecedents: the consequent of |=> starts immediately
  p10: assert property ((t == 5)[*0:1] |=> t != 3); // fails
  p11: assert property ((t == 5)[*0:1] |-> t == 5);

  // no nonempty match
  c0: cover property (t == 0 intersect (t == 0)[*0]);

endmodule
