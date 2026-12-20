module edge_updates(input wire clk, d, output reg positive, previous, sampled);
  always @(posedge clk) begin
    previous <= positive;
    positive <= d;
  end
  always @(negedge clk)
    sampled <= !d;

  p_nba: assert property (@(posedge clk) previous == positive);
  p_sample: assert property (@(posedge clk) !sampled);
endmodule

module reset_events(input wire clk, rst_n, d, output reg q, mirror);
  always @(posedge clk or negedge rst_n)
    if (!rst_n) q <= 1'b0;
    else q <= d;

  always @(posedge clk, negedge rst_n)
    mirror <= rst_n && d;

  p: assert property (@(posedge clk) q == mirror);
endmodule

module sensitivity(input wire clk, a, b, input wire [3:0] bus,
                   output reg star, paren_star, ored, comma, bare, wide);
  reg tmp, result;
  always @(a or b) begin
    if (a) tmp = 1;
    else tmp = b;
    result = tmp;
  end
  always @* star = a | b;
  always @(*) paren_star = a | b;
  always @(a or b) ored = a | b;
  always @(a, b) comma = a | b;
  always @a bare = a;
  always @bus wide = bus[0];

  p: assert property (@(posedge clk)
    star == (a | b) && paren_star == star && ored == star &&
    comma == star && result == star && bare == a && wide == bus[0]);
endmodule

module multiple_clocks(input wire clk1, clk2, d, output reg q1, q2
`ifndef LEGACY_ONLY
                       , output reg q_ff
`endif
);
  always @(posedge clk1) q1 <= d;
  always @(posedge clk2) q2 <= d;
`ifndef LEGACY_ONLY
  always_ff @(posedge clk1) q_ff <= d;
`endif
`ifdef CHECK_CLK2
  p: assert property (@(posedge clk2) !q1 && !q2);
`else
  p: assert property (@(posedge clk1) !q1 && !q2
`ifndef LEGACY_ONLY
                     && !q_ff
`endif
  );
`endif
endmodule

module mixed_sensitivity(input wire clk, rst_n, d, output reg q, expected);
  always @(posedge clk or rst_n) q <= d;
  always @(posedge clk) expected <= d;
  p: assert property (@(posedge clk) q == expected);
endmodule

module expression_sensitivity(input wire clk, a, b, output reg q);
  always @(a & b) q = a | b;
  p: assert property (@(posedge clk) q == (a | b));
endmodule

module incomplete(input bit clk, a, b, c, output bit y, z);
  always @(a) y = b;
  always @(a or b) z = a & b & c;
  p: assert property (@(posedge clk) y == b && z == (a & b & c));
endmodule
