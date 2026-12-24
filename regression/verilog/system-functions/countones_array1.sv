module main(input [1:0] i, input [5:0] d);

  logic [5:0] a [1:0][3:0], b;

  always_comb begin
    a[0][3] = d;
    a[i[0]][i] = 3;
    b = $countones(a[0][3]);
  end

  p0: assert final (b == $countones(d));

endmodule
