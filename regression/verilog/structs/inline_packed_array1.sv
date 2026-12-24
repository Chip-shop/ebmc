// 1800-2017 A.2.2.1: packed dimensions after the member list
module main;

  struct packed { logic [2:0] a; } [3:0] x = 12'b100_100_101_000;
  struct packed { logic a; logic [2:0] b; } [1:0][3:0] y = 32'h1234_5678;
  union packed { logic [7:0] a; logic [1:0][3:0] b; } [1:0] u = 16'hcdef;
  union packed { logic [3:0] a; logic [3:0] b; } [1:0][2:0] v = 24'h123456;

  // in a member and in a typedef
  typedef struct packed {
    struct packed { logic [1:0] a; } [2:0] m;
    logic n;
  } [1:0] t;
  t s = 14'b10_01_11_0_00_00_00_1;

  p1: assert final ($bits(x) == 12 && x[3].a == 4 && x[1].a == 5);
  p2: assert final ($bits(y) == 32 && y[1][3].b == 1 && y[0][3].b == 5);
  p3: assert final ($bits(u) == 16 && u[1].a == 8'hcd && u[0].b[1] == 4'he);
  p4: assert final ($bits(v) == 24 && v[1][2].a == 1 && v[0][1].b == 5);
  p5: assert final ($bits(t) == 14 && s[1].m[2].a == 2 && s[0].n);

endmodule
