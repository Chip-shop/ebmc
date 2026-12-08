// sixteen 32-bit lanes that multiply into each other: the SMT2 encoding at
// bound 2 (about 370 KB) is far above the 64 KiB of a pipe
module wide(input clk, input [31:0] in);
  reg [511:0] s = 512'd0;
  integer i;
  always @(posedge clk)
    for(i = 0; i < 16; i = i + 1)
      s[i*32 +: 32] <= s[((i + 1) % 16)*32 +: 32] * 32'd3 + in + i;
  p_lane: assert property (@(posedge clk) s[31:0] != 32'hdeadbeef);
endmodule
