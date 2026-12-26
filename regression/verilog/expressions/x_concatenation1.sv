module main(input clk, input [3:0] i1, r1, input [1:0] r0);
  wire [3:0] w = r1 > 3 ? 4'bxxxx : {3'b0, i1[r0 +: 2] == r1[1:0]};
  p0: assert property (@(posedge clk) r1 <= 3 |-> w <= 1);
  p1: assert property (@(posedge clk) w != 1);
endmodule
