module main(input clk, input [2:0] i, input [7:0] d);

  // a variable-index write to a packed array writes the declared element
  bit [3:1][7:0] p = {8'd7, 8'd6, 8'd5};
  always @(posedge clk) if(i >= 1 && i <= 3) p[i] <= d;

  p_lo: assert property (@(posedge clk) i == 1 |=> p[1] == $past(d));
  p_hi: assert property (@(posedge clk) i == 3 |=> p[3] == $past(d));

  bit [-1:-2][7:0] n = {8'd6, 8'd5};
  always @(posedge clk) if(i == 0) n[-2] <= d; else if(i == 1) n[$signed(i) - 2] <= d;

  p_neg: assert property (@(posedge clk) i == 1 |=> n[-1] == $past(d));

endmodule
