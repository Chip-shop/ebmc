// A zero divisor gives x (1800-2017 11.4.3), also for 0 / 0 and for constants.
// An x condition merges the branches (11.4.11), and the x of the result is 0
// in a two-state variable.
module main(input clk, input bit [1:0] a, b);
  bit [3:0] x, y, z, w, v;
  always_comb begin
    x = (2'b00 / 2'b00) ? 4'b1100 : 4'b0011;
    y = (2'b01 / 2'b00) ? 4'b1100 : 4'b0011;
    z = (2'b00 % 2'b00) ? 4'b1100 : 4'b0011;
    w = (2'b01 % 2'b00) ? 4'b1100 : 4'b0011;
    v = (a / b) ? 4'b1100 : 4'b0011;
  end
  // A constant divisor that is not zero gives no x.
  wire [3:0] q = {a, b} / 4, r = {a, b} % 4;
  p_known: assert property (@(posedge clk) q === {2'b0, a} && r === {2'b0, b});
  p_div: assert property (@(posedge clk) x == 0 && y == 0);
  p_mod: assert property (@(posedge clk) z == 0 && w == 0);
  p_dynamic: assert property (@(posedge clk) b == 0 |-> v == 0);
  r_div: assert property (@(posedge clk) x != 0);
  r_mod: assert property (@(posedge clk) z != 0);
  r_dynamic: assert property (@(posedge clk) v != 0);
endmodule
