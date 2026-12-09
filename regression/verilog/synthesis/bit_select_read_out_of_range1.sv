module main(input clk, input [1:0] i);

  // out of range, a two-state bit-select reads 0 (1800-2017 11.5.1)
  bit [9:8] a = 2'b01;
  bit [9:8] b = 2'b10;
  p_a: assert property (@(posedge clk) a[i] == 1'b0);
  p_b: assert property (@(posedge clk) b[i] == 1'b0);

  // bit [1:-8] v: v[0] and v[1] are internal bits 8 and 9
  bit [1:-8] v = 10'b01_0000_0000;
  p0: assert property (@(posedge clk) i == 0 -> v[i] == 1'b1);
  p1: assert property (@(posedge clk) i == 1 -> v[i] == 1'b0);

  // ascending bit [0:7] with a 2-bit index: (7 - i) must not wrap
  bit [0:7] c = 8'b0100_0000;
  p_asc: assert property (@(posedge clk) i == 1 -> c[i] == 1'b1);

endmodule
