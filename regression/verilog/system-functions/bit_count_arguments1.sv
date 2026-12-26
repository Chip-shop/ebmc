module main(input bit [3:0] a, input bit b);

  struct packed { logic [1:0] x, y; } s;
  logic [1:0][1:0] p;
  logic [1:0] u [1:0];

  assign s = a;
  assign p = a;
  assign u[0] = a[1:0], u[1] = a[3:2];

  // a scalar
  p0: assert final ($countones(b) == b && $countbits(b, 1'b1) == b);
  p1: assert final ($onehot(b) == b && $onehot0(b));

  // packed and unpacked aggregates
  p2: assert final ($onehot(s) == $onehot(a) && $onehot0(p) == $onehot0(a));
  p3: assert final ($countones(u) == $countones(a));
  p4: assert final ($countbits(p, 1'b1) == $countones(a));

endmodule
