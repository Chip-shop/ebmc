// The condition of disable iff is read after the clock edge, when the
// registers have been updated, and the property before it (1800-2017 16.12).
module child(input clk, input d, output logic q);
  initial q = 0;
  always_ff @(posedge clk) q <= d;
endmodule

module main(input clk, input a, b);
  logic busy = 0;
  always_ff @(posedge clk) busy <= !busy;

  // In every second attempt, busy is sampled as 1 and is 0 after the edge.
  p_false: assert property (@(posedge clk) disable iff (busy) !busy);
  p_true: assert property (@(posedge clk) disable iff (!busy) !busy);
  c_false: cover property (@(posedge clk) disable iff (busy) !busy);
  c_true: cover property (@(posedge clk) disable iff (busy) busy);

  // via wires, ports, and the connection of a part of a word
  wire [1:0] part;
  child c0(clk, !part[0], part[0]);
  child c1(clk, a, part[1]);
  wire not_ready = !part[0];
  w_false: assert property (@(posedge clk) disable iff (part[0]) !part[0]);
  w_true: assert property (@(posedge clk) disable iff (not_ready) !part[0]);
  // part[1] has the value of a after the edge
  i_true: assert property (@(posedge clk) disable iff (part[1]) !a);
  i_false: assert property (@(posedge clk) disable iff (part[1]) !part[1]);

  // an attempt of two cycles that starts at t and ends at t+1
  logic [3:0] t = 0;
  always_ff @(posedge clk) if(t != 15) t <= t + 1;
  m_before: assert property (@(posedge clk) disable iff (t == 2) t == 2 |=> 0);
  m_start: assert property (@(posedge clk) disable iff (t == 3) t == 2 |=> 0);
  m_end: assert property (@(posedge clk) disable iff (t == 4) t == 2 |=> 0);
  m_after: assert property (@(posedge clk) disable iff (t == 5) t == 2 |=> 0);

  // An input holds its value over the edge.
  o_true: assert property (@(posedge clk) disable iff (b || t == 4)
    t == 2 |=> b);
  o_false: assert property (@(posedge clk) disable iff (b || t == 5)
    t == 2 |=> b);

  // b may change between the edges, while t does not
  x_first: assert property (@(posedge clk) disable iff (b && t == 3)
    t == 2 |-> !b);
  x_mixed: assert property (@(posedge clk) disable iff (b && t == 3)
    t == 2 |=> 0);
  x_rose: assert property (@(posedge clk) disable iff ($rose(busy)) a);
endmodule
