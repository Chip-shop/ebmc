module main(input clk, input x);

  // Reading w[0][0] converts all of w[0], before w[0][1] is defined.
  wire [1:0][1:0] w;
  wire a = w[0][0], b = w[0][1];

  assign w[0][0] = x;
  assign w[0][1] = a;
  assign w[1] = 2'b11;

  // must fail
  p0: assert property (@(posedge clk) !b);

endmodule
