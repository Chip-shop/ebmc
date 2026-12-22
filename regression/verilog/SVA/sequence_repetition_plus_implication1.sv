module main(input clk);
  reg [3:0] x = 0;
  always @(posedge clk)
    x <= x + 1;

  // p[+] |=> q triggers admits_empty() on un-lowered sva_sequence_repetition_plus
  p0: assert property ((x == 0)[+] |=> x == 1);
  p1: assert property ((x == 0)[+] |=> x == 2);
endmodule
