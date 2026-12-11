module main(input clk);
  // c reaches 3 before every path dead-ends against the assumption at c = 5
  reg [3:0] c = 0;
  always @(posedge clk) c <= c + 1;
  a: assume property (c != 5);
  p: assert property (c != 3);
endmodule
