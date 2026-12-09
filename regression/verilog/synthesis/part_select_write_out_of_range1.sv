module main(input clk, input [1:0] i, input [2:0] j, input signed [4:0] s);

  // out of range, an indexed part-select write keeps only its in-range bits
  bit [9:8] v = 2'b00;
  always @(posedge clk) v[i +: 1] <= 1'b1;
  p_off: assert property (@(posedge clk) v == 2'b00);

  bit [7:0] w = 8'h00;
  always @(posedge clk) w[s +: 4] <= 4'hF;
  p_top: assert property (@(posedge clk) s == 6 |=> w == ($past(w) | 8'hC0));
  p_low: assert property (@(posedge clk) s == -2 |=> w == ($past(w) | 8'h03));
  p_out: assert property (@(posedge clk) (s >= 8 || s <= -4) |=> w == $past(w));

  bit [9:2] d = 8'h00;
  bit [2:9] u = 8'h00;
  always @(posedge clk) d[j -: 2] <= 2'b11;
  always @(posedge clk) u[j +: 2] <= 2'b11;
  p_d0: assert property (@(posedge clk) j == 0 |=> d == $past(d));
  p_d3: assert property (@(posedge clk) j == 3 |=> d == ($past(d) | 8'h03));
  p_u0: assert property (@(posedge clk) j == 0 |=> u == $past(u));
  p_u2: assert property (@(posedge clk) j == 2 |=> u == ($past(u) | 8'hC0));

endmodule
