module child(input clk, d);
  logic q;
  always_ff @(posedge clk) q <= d;
  wire data = d ? q : 1'bx;
  wire flush = data || q;
endmodule

module main(input clk, d, en, input [3:0] n);
  child u(clk, d);
  // After the edge, flush is 1 for d=1 and free for d=0.
  a: assert property (@(posedge clk) disable iff (u.flush) d);
  b: assert property (@(posedge clk) disable iff (u.flush) !d);

  logic [3:0] r;
  always_ff @(posedge clk) r <= n;
  wire [3:0] raw = en ? r : 4'bxxxx;
  wire [3:0] w = raw | r;
  known: assert property (@(posedge clk) disable iff (w[0]) !n[0]);
  free_bit: assert property (@(posedge clk) disable iff (w[0]) en || n[0]);

  // A register-dependent mask introduces an input of its own.
  wire m = u.q || 1'bx;
  mixed: assert property (@(posedge clk) disable iff (m) d |=> !d);
  fresh: assert property (@(posedge clk) disable iff (!m) d || m);

  // The input-only sample holds over the edge, including in a disjunction.
  wire x = en && 1'bx;
  held: assert property (@(posedge clk) disable iff (!x || u.q) x);
  start: assert property (@(posedge clk) disable iff (x || u.q) d |=> 0);
  pending: assert property (@(posedge clk) disable iff (x || u.q) !d |=> 0);

  wire conflict;
  assign conflict = u.q;
  assign conflict = en;
  multiple: assert property (@(posedge clk) disable iff (conflict) !d);
endmodule
