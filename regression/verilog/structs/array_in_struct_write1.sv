module main(input clk, input [2:0] i);

  // a Boolean array in a struct, written at a variable index (SMT2 without datatypes)
  typedef struct { bit a [0:1]; } T;
  T s;
  initial s.a[0] = 0;
  always @(posedge clk) s.a[i] <= 1;

  p0: assert property (@(posedge clk) i == 4 |=> s.a[0] == $past(s.a[0]));

endmodule
