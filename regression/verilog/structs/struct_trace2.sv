module main(input clk);

  typedef struct packed {
    logic [1:0] a;
    logic b;
  } inner_t;

  typedef struct packed {
    inner_t i;
    logic [2:0] c;
  } outer_t;

  typedef union packed {
    logic [2:0] w;
    inner_t n;
  } u_t;

  inner_t s;
  outer_t o;
  u_t u;
  inner_t arr [1:0];

  initial begin
    s = '0;
    o = '0;
    u = '0;
    arr[0] = '0;
    arr[1] = '0;
  end

  always_ff @(posedge clk) begin
    s.a <= s.a + 1;
    s.b <= !s.b;
    o.i <= s;
    o.c <= o.c + 1;
    u.w <= {s.a, 1'b1};
    arr[1] <= s;
    arr[0] <= arr[1];
  end

  // fails in the fourth state
  p0: assert property (@(posedge clk)
    !(o.i.a == 2 && o.c == 3 && u.n.a == 2 && arr[0].a == 1));

endmodule
