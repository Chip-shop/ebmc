module main(input [3:0] x, input signed [3:0] y, input b);

  // the bounds of a range and the left-hand side differ in width
  assert final ((x inside {[0:4], [3'd6:9]}) == (x <= 4 || (x >= 6 && x <= 9)));
  assert final ((x inside {[5'd1:5'd2]}) == (x == 1 || x == 2));
  assert final ((x inside {4'd1, [14:15]}) == (x == 1 || x >= 14));
  assert final ((y inside {[-3:2]}) == (y >= -3 && y <= 2));
  assert final ((b inside {[0:0]}) == !b);
  // the left-hand side is four-valued
  assert final ((x[y[0] +: 2] inside {[1:2]}) == (x[y[0] +: 2] == 1 || x[y[0] +: 2] == 2));

endmodule
