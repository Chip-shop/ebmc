module main;

  // The upper bits of the result are one, although all operands are 0 or 1.
  logic [2:0] a, b, x;

  always_comb begin
    a = 3'b000;
    b = 3'b001;
    x = a ~^ b;
  end

  p0: assert final (x == 3'b110);
  p1: assert final ((3'b000 ~^ 3'b001) == 3'b110);

endmodule
