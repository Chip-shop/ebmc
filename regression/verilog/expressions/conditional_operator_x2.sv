// 1800-2017 11.4.11: if the condition is x or z, the result is the value of
// the branches if they are equal. Otherwise, it is the default value of the
// type, which is zero for real (Table 7-1).
module main(input clk);

  parameter real r = 1.5, q = 2.5;

  real assigned, y;
  wire [3:0] same = 1'bx ? r : r, different = 1'bx ? r : q;
  wire compared = (1'bx ? r : r) < q;
  assign assigned = 1'bx ? r : r;
  always_comb y = 1'bx ? r : r;

  equal: assert property (@(posedge clk) (1'bx ? r : r) == 1.5);
  equal_z: assert property (@(posedge clk) (1'bz ? r : r) == 1.5);
  not_equal: assert property (@(posedge clk) (1'bx ? r : q) == 0);
  mixed: assert property (@(posedge clk) (1'bx ? 2 : 2.0) == 2);
  some_one: assert property (@(posedge clk) (2'b1x ? r : q) == 1.5);
  variables: assert property (@(posedge clk) y == 1.5 && assigned == 1.5);
  net_equal: assert property (@(posedge clk) same == 2);
  net_compared: assert property (@(posedge clk) compared);
  net_not_equal: assert property (@(posedge clk) different == 0);

endmodule
