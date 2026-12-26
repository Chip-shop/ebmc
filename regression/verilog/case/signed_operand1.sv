// The signing cast of a case operand has one argument only.
module main(input clk, input logic [1:0] a);
  logic s, u;
  always_comb case($signed(a)) 2'sb11: s = 1; default: s = 0; endcase
  always_comb case($unsigned(a)) 2'b11: u = 1; default: u = 0; endcase
  p: assert property (@(posedge clk) s == (a == 3) && u == (a == 3));
endmodule
