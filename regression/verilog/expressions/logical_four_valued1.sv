module main(input [4:0] v, input [1:0] i, input a);

  // v[i +: 2] is four-valued.  It is true when it is nonzero, not when
  // bit 0 is set.
  p0: assert final ((!v[i +: 2]) == (v[i +: 2] == 0));
  p1: assert final ((v[i +: 2] -> a) == (v[i +: 2] == 0 || a));
  p2: assert final ((v[i +: 2] <-> a) == ((v[i +: 2] != 0) == a));

  // v[i + 2 +: 2] is x or partially x when i is 2 or 3
  p3: assert final (a -> (!a -> v[i + 2 +: 2]));
  p4: assert final (v[i + 2 +: 2] -> 1);

endmodule
