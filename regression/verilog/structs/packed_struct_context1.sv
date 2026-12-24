module main(input [3:0] x, y, input signed [3:0] s);

  typedef struct packed { logic c; logic [3:0] v; } sum_t;
  typedef union packed { logic [4:0] raw; sum_t sum; } union_t;

  // The width of the left-hand side is the context of the addition:
  // 1800-2017 11.6.  The carry must not be lost.
  sum_t st, sign;
  union_t un;
  logic [0:0][4:0] ar;

  assign st = x + y;
  assign un = x + y;
  assign ar = x + y;
  assign sign = s;

  function automatic sum_t f(input logic [3:0] a, b);
    return a + b;
  endfunction

  wire [4:0] ret = f(x, y);

  p0: assert final (st.c == (x + y > 15));
  p1: assert final (un.raw == st);
  p2: assert final (ar == st);
  p3: assert final (ret == st);
  // sign extension
  p4: assert final (sign.c == s[3] && sign.v == s);

endmodule
