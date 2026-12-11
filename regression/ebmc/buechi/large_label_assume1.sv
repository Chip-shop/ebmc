module main(input clk, valid, c0, c1, c2, c3, c4, c5, c6, c7, c8, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, q0, q1, q2, q3, q4, q5, q6, q7, q8, y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20);
  // F(P) or F(!P): ltl2tgba must see the complementary eventualities
  a0: assume property (@(posedge clk)
    (s_eventually (c0 && c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8)) or (s_eventually !(c0 && c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8)));
  // the same with the complement written by De Morgan's law
  a1: assume property (@(posedge clk) always (valid and
    ((s_eventually (c0 && c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8)) or (s_eventually (!c0 || !c1 || !c2 || !c3 || !c4 || !c5 || !c6 || !c7 || !c8)))));
  // a 17-leaf state predicate next to the eventualities
  a2: assume property (@(posedge clk) always ((valid && (x0 || x1) && (x2 || x3) && (x4 || x5) && (x6 || x7) && (x8 || x9) && (x10 || x11) && (x12 || x13) && (x14 || x15)) and
    ((s_eventually (q0 && q1 && q2 && q3 && q4 && q5 && q6 && q7 && q8)) or (s_eventually !(q0 && q1 && q2 && q3 && q4 && q5 && q6 && q7 && q8)))));
  // a 21-leaf conjunction
  a3: assume property (@(posedge clk) always (valid and
    ((s_eventually (y0 && y1 && y2 && y3 && y4 && y5 && y6 && y7 && y8 && y9 && y10 && y11 && y12 && y13 && y14 && y15 && y16 && y17 && y18 && y19 && y20)) or (s_eventually !(y0 && y1 && y2 && y3 && y4 && y5 && y6 && y7 && y8 && y9 && y10 && y11 && y12 && y13 && y14 && y15 && y16 && y17 && y18 && y19 && y20)))));
  p0: assert property (@(posedge clk) valid);
endmodule
