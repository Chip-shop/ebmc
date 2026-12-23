module main(input clk);

  reg [3:0] step;
  initial step = 0;
  always @(posedge clk) if(step != 15) step <= step + 1;

  wire start = step == 0;

  // A disable condition is read after the clock edge (1800-2017 16.12).
  // Hence disable iff (step == 1) disables at frame 0.

  // The selected branch fails at frame 1; the other branch ends at 4.
  if_a_start: assert property (start |-> accept_on (step == 0)
    if(step == 0) nexttime step == 2 else nexttime [4] step == 4);
  if_a_at: assert property (start |-> accept_on (step == 1)
    if(step == 0) nexttime step == 2 else nexttime [4] step == 4);
  if_a_after: assert property (start |-> accept_on (step == 2)
    if(step == 0) nexttime step == 2 else nexttime [4] step == 4);
  sync_if_a_after: assert property (start |-> sync_accept_on (step == 2)
    if(step == 0) nexttime step == 2 else nexttime [4] step == 4);
  case_a_after: assert property (start |-> accept_on (step == 2)
    case(step) 4'd0: nexttime step == 2; default: nexttime [4] step == 4; endcase);
  disable_if_start: assert property (disable iff (step == 1)
    start |-> if(step == 0) nexttime step == 2 else nexttime [4] step == 4);
  disable_if_at: assert property (disable iff (step == 2)
    start |-> if(step == 0) nexttime step == 2 else nexttime [4] step == 4);
  disable_if_after: assert property (disable iff (step == 3)
    start |-> if(step == 0) nexttime step == 2 else nexttime [4] step == 4);

  // always [0:3] fails at frame 1, its first false frame.
  disable_always_start: assert property (disable iff (step == 1)
    start |-> always [0:3] step != 1);
  disable_always_at: assert property (disable iff (step == 2)
    start |-> always [0:3] step != 1);
  disable_always_after: assert property (disable iff (step == 3)
    start |-> always [0:3] step != 1);

  // The selected branch succeeds at frame 1.
  if_r_at: assert property (start |-> reject_on (step == 1)
    if(step == 0) nexttime step == 1 else nexttime [4] step == 4);
  if_r_after: assert property (start |-> reject_on (step == 2)
    if(step == 0) nexttime step == 1 else nexttime [4] step == 4);
  sync_if_r_after: assert property (start |-> sync_reject_on (step == 2)
    if(step == 0) nexttime step == 1 else nexttime [4] step == 4);

  // ##[1:3] fails at frame 3 and succeeds at its earliest match.
  range_a_at: assert property (start |-> accept_on (step == 3) ##[1:3] step == 9);
  range_a_after: assert property (start |-> accept_on (step == 4) ##[1:3] step == 9);
  disable_range_at: assert property (disable iff (step == 4) start |-> ##[1:3] step == 9);
  disable_range_after: assert property (disable iff (step == 5) start |-> ##[1:3] step == 9);
  range_r_at: assert property (start |-> reject_on (step == 1) ##[1:3] step == 1);
  range_r_after: assert property (start |-> reject_on (step == 2) ##[1:3] step == 1);

  // A vacuous implication succeeds at the attempt's first frame.
  vacuous_r: assert property (start |-> reject_on (step == 2) (step == 5 |-> ##2 step == 9));
  vacuous_r_start: assert property (start |-> reject_on (step == 0) (step == 5 |-> ##2 step == 9));

  // Disjuncts that each decide at one frame: the 'or' fails at 3 and
  // succeeds at 1.
  or_a_at: assert property (start |-> accept_on (step == 3)
    (nexttime step == 9 or nexttime [3] step == 9));
  or_a_after: assert property (start |-> accept_on (step == 4)
    (nexttime step == 9 or nexttime [3] step == 9));
  or_r_after: assert property (start |-> reject_on (step == 2)
    (nexttime step == 1 or nexttime [3] step == 9));

  // nested: the inner reject_on succeeds at frame 1
  nested_r_after: assert property (start |-> reject_on (step == 3)
    reject_on (step == 4) nexttime step == 1);
  nested_r_at: assert property (start |-> reject_on (step == 1)
    reject_on (step == 4) nexttime step == 1);

endmodule
