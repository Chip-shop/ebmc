module leaf(input clk, i);
  wire [2:0] u;
  assign u[0] = i;
endmodule
module top(input clk, i);
  leaf left(clk,i), right(clk,i);
  p_existing: assert property (@(posedge clk) left.u[0] == i);
endmodule
