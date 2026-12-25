module main(input clk, input [3:0] a);

  // A concurrent assertion uses the value that an automatic variable has
  // at the assertion, not its sampled value (1800-2017 16.14.6.1).
  always_ff @(posedge clk) begin
    automatic logic [3:0] x = a;
    p0: assert property (x == a);
  end

endmodule
