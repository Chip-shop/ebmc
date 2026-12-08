// proves only with all of -I include, -D EVEN, -l lib/one.v and -y ydir
`include "step.vh"
module options(input clk);
  wire [3:0] a, b;
  one u_one(a);
  two u_two(b);
  reg [3:0] x = 0;
`ifdef EVEN
  always @(posedge clk) x <= x + `STEP;
`else
  always @(posedge clk) x <= x + 1;
`endif
  p_even: assert property (@(posedge clk) x[0] == 1'b0 && a + b == 4'd3);
endmodule
