module main(input clk);

  // The base type provides the width for the initializers (1800-2017 6.19).
  enum logic [7:0] { A = ~2'b0, B = 8'd3, C } unsigned_enum;
  enum logic [3:0] { D = 3'd7 + 3'd1, E } sum_enum;
  enum logic signed [7:0] { F = -2'sd1 } signed_enum;
  enum logic { H = ~1'b1, I } scalar_enum;
  enum { J = ~2'b0 } int_enum;

  // expected to pass
  pA: assert property (@(posedge clk) A == 8'hff);
  pB: assert property (@(posedge clk) B == 3 && C == 4);
  pD: assert property (@(posedge clk) D == 8 && E == 9);
  pF: assert property (@(posedge clk) F == -1);
  pH: assert property (@(posedge clk) H == 0 && I == 1);
  pJ: assert property (@(posedge clk) J == -1);

endmodule
