module main(input clk, input [1:0] i);

  // bit [1:-8] v: v[0] and v[1] are internal bits 8 and 9
  bit [1:-8] v = '0;
  always @(posedge clk) v[i] <= 1'b1;

  p0: assert property (@(posedge clk) i == 0 |=> v[0]);
  p1: assert property (@(posedge clk) i == 1 |=> v[1]);
  p_low: assert property (@(posedge clk) v[-8] == 0 && v[-7] == 0);

  // ascending bit [0:7] with a 2-bit index: (7 - i) must not wrap
  bit [0:7] a = '0;
  always @(posedge clk) a[i] <= 1'b1;
  p_asc: assert property (@(posedge clk) i == 1 |=> a[1]);

endmodule
