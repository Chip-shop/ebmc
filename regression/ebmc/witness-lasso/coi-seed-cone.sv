module main(input clk, input i);
  // the cone of p
  reg a = 0;
  always @(posedge clk) a <= i;
  m: assume property (@(posedge clk) i);
  p: assert property (@(posedge clk) !a);

  // outside of it: drivers of struct members and array elements
  typedef struct packed {logic [1:0] f; logic [1:0] g;} st;
  st s;
  wire [1:0][1:0] u, v;
  reg [2:0] c = 0;
  always @(posedge clk) c <= c + 1;
  assign s.f = c[1:0];
  assign s.g = u[1];
  assign u = {s.f, v[1]};
  assign v[1] = {a, c[2]};
`ifdef CONTRADICTION
  // no run reaches c == 6
  wire [1:0] x, y;
  assign x[0] = y[0];
  assign y[0] = x[0] ^ (c == 6);
`endif
endmodule
