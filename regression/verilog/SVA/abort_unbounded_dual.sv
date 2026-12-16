module main(input clk, input b);

  reg [3:0] t;
  initial t = 0;
  always @(posedge clk) t <= t + 1;

  // The negation of always [1:$] b is s_eventually [1:$] !b, which has no
  // decision frame within the bound.
  check_reject: assert property (t == 0 |-> reject_on (t == 2) always [1:$] b);

  control: assert property (t != 0);

endmodule
