checker copy(input bit clk, d, output bit q);
  always_ff @(posedge clk) q <= d;
endchecker
module main(input bit clk, d);
  bit q;
  copy c(clk, d, q);
endmodule
