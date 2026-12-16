module main(input clk);

  reg [3:0] step;
  initial step = 0;
  always @(posedge clk) if(step != 15) step <= step + 1;

  // The only attempt that can match starts at 1 and completes at 2.
  disabled_at_end: cover property (disable iff (step == 2) nexttime step == 2);
  disabled_later: cover property (disable iff (step == 3) nexttime step == 2);
  sequence_disabled_at_end: cover sequence (disable iff (step == 2) step == 1 ##1 step == 2);
  sequence_disabled_later: cover sequence (disable iff (step == 3) step == 1 ##1 step == 2);

  // The abort at 1 accepts while the match at 3 is still pending.
  accept_pending: cover property (accept_on (step == 1) ##2 step == 9);

endmodule
