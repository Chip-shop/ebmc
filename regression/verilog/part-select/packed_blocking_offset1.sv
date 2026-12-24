module main(input [7:0] i, input [1:0] j);

  logic [1:0][4:1] a;
  logic [1:0][1:4] b;
  struct packed { logic [4:1] m, n; } c;
  logic ra, rb, rc;

  // The range of the selected element or member applies when the variable
  // has been assigned in the same block.
  always_comb begin
    a = i;
    b = i;
    c = i;
    ra = a[1][j + 1];
    rb = b[1][j + 1];
    rc = c.m[j + 1];
  end

  p0: assert final (ra == i[4 + j]);
  p1: assert final (rb == i[7 - j]);
  p2: assert final (rc == i[4 + j]);

endmodule
