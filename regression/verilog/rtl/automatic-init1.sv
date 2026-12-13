// An automatic variable is initialized on each entry to its block; a
// static one once, before any procedure starts (1800-2017 6.21).
module main(input clk, input [7:0] a);
  logic [7:0] y;
  always_comb begin
    automatic logic [7:0] x = a;
    y = x;
  end
  p_stable: assert property (@(posedge clk) ##1 $stable(y));
  p_follow: assert property (@(posedge clk) y == a);

  logic [7:0] q;
  always_ff @(posedge clk) begin
    automatic logic [7:0] t = a;
    q <= t;
  end
  p_ff_stable: assert property (@(posedge clk) ##2 $stable(q));

  logic [7:0] s;
  always_comb begin
    static logic [7:0] u = a;
    s = u;
  end
  p_static: assert property (@(posedge clk) ##1 $stable(s));

  // Without an initializer, an automatic variable gets the default of its
  // type on each entry (6.8), e.g., 0 for int.
  int y_int;
  always_comb begin
    automatic int xi;
    y_int = xi;
    xi = a;
  end
  p_int: assert property (@(posedge clk) y_int == 0);

  // An unpacked array defaults elementwise.
  int y_array;
  always_comb begin
    automatic int xa [2];
    y_array = xa[1];
    xa[1] = a;
  end
  p_array: assert property (@(posedge clk) y_array == 0);

  // Four-state bits default to x, an unconstrained value: 0 is not proved,
  // also for logic and integer, which are stored two-valued.
  logic [7:0] y_logic;
  always_comb begin
    automatic logic [7:0] xl;
    y_logic = xl;
    xl = a;
  end
  p_logic_x: assert property (@(posedge clk) y_logic == 0);

  integer y_integer;
  always_comb begin
    automatic integer xn;
    y_integer = xn;
    xn = a;
  end
  p_integer_x: assert property (@(posedge clk) y_integer == 0);

  // A struct is defaulted memberwise: 0 for the two-state member, x for
  // the four-state one.
  typedef struct { int i; logic [7:0] l; } mixed_t;
  int y_mixed_i;
  logic [7:0] y_mixed_l;
  always_comb begin
    automatic mixed_t m;
    y_mixed_i = m.i;
    y_mixed_l = m.l;
    m.i = a;
    m.l = a;
  end
  p_mixed_two: assert property (@(posedge clk) y_mixed_i == 0);
  p_mixed_four: assert property (@(posedge clk) y_mixed_l == 0);
endmodule
