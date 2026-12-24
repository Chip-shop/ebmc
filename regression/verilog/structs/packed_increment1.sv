module main(input [3:0] a);

  struct packed { logic [1:0] x, y; } s;
  logic [1:0][1:0] p;

  always_comb begin
    s = a;
    s++;
    p = a;
    --p;
  end

  p0: assert final (s == 4'(a + 1));
  p1: assert final (p == 4'(a - 1));

endmodule
