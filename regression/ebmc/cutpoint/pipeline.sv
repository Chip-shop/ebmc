// m is driven by the output port of s0. Cutting it frees what s1 reads,
// while s2 masks the high bits of whatever m is.
module stage(input clk, input rst, input [7:0] d, output reg [7:0] q);
  always @(posedge clk)
    if(rst) q <= 0; else q <= d;
endmodule

module pipe(input clk, input rst, input [7:0] in);
  wire [7:0] m, out, out2;
  stage s0(clk, rst, in & 8'h0F, m);
  stage s1(clk, rst, m, out);
  stage s2(clk, rst, m & 8'h0F, out2);
  p_hi: assert property (@(posedge clk) rst || out[7:4] == 4'd0);
  p_mask: assert property (@(posedge clk) rst || out2[7:4] == 4'd0);
endmodule
