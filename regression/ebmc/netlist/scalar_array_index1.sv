module main(input clk, input [1:0] i);

  // an array whose elements are scalars
  logic a [0:1][0:2];

  always_comb begin
    a[0][0] = 0; a[0][1] = 1; a[0][2] = 0;
    a[1][i[1]] = a[0][i[0]];
  end

  p0: assert property (@(posedge clk) a[1][i[1]] == i[0]);

endmodule
