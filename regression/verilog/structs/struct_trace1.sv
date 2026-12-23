module main(input clk, input [1:0] x);

  struct packed {
    logic [1:0] a;
    logic b;
  } s;

  struct {
    struct { logic [1:0] a; bit b; } e[1:0];
  } r;

  union packed {
    logic [1:0] w;
    struct packed { logic h, l; } n;
  } u;

  assign s = '{a: x, b: 1'b1};
  assign u.w = x;

  // these write a member of an array element
  always_ff @(posedge clk) begin
    r.e[1].a <= x;
    r.e[0].b <= 1;
  end

  // must fail
  p0: assert property (@(posedge clk) !(s.a == 2'b10 && r.e[1].a == 2'b01));

endmodule
