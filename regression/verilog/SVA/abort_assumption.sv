module main(input clk, input [3:0] in);

  reg [3:0] step;
  initial step = 0;
  always @(posedge clk) if(step != 15) step <= step + 1;

  // The consequent can fail before its last frame, so the assumption
  // cannot be encoded.
  A: assume property (disable iff (step == 7) step == 0 |-> in == 1 ##1 in == 2);

  // refuted only without the assumption
  p: assert property (step == 0 |-> in == 1);

  // covered only without the assumption
  c: cover property (step == 0 && in == 0);

endmodule
