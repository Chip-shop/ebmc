module main(input wire clk, input bit a, input bit b, input bit [3:0] x, input bit [3:0] y);

  // A scalar is a one-bit vector, so a < b is !a && b.
  p_lt: assert property (@(posedge clk) (a < b) == (!a && b));
  p_le: assert property (@(posedge clk) (a <= b) == (!a || b));
  p_gt: assert property (@(posedge clk) (a > b) == (a && !b));
  p_ge: assert property (@(posedge clk) (a >= b) == (a || !b));

  // a vector comparison
  p_vec: assert property (@(posedge clk) (x < y) |-> x != 4'd15);

  // a < b needs a == 0, so c_imp is not reachable
  c_imp: cover property (@(posedge clk) (a < b) && a);
  c_lt: cover property (@(posedge clk) a < b);

  // 'inside' compares a range's bounds with >= and <=
  p_inside: assert property (@(posedge clk) (a inside {[b:b]}) == (a == b));
  c_inside: cover property (@(posedge clk) (a inside {[b:b]}) && (a != b));

endmodule
