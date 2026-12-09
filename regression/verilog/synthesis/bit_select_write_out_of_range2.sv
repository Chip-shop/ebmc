module main(
  input clk, input bit [3:0] i, input bit [7:0] j,
  input bit [64:0] k, input bit [63:0] c);

  // the index is the bit position: a shift past the width writes nothing
  reg [7:0] v = 8'h00;
  always @(posedge clk) v[i] <= 1'b1;
  p_in: assert property (@(posedge clk) i == 5 |=> v[5]);
  p_out: assert property (@(posedge clk) i >= 8 |=> v == $past(v));

  // an index wider than the vector is range checked
  reg [3:0] w = 4'h0;
  always @(posedge clk) w[j] <= 1'b1;
  p_wide: assert property (@(posedge clk) j >= 4 |=> w == $past(w));

  // an index of more than size_t bits is range checked: only bit 64 set
  reg [127:0] u = '0;
  always @(posedge clk) u[k] <= 1'b1;
  p_65: assert property (@(posedge clk)
    k == 65'h1_0000_0000_0000_0000 |=> u == $past(u));

  // a 64-bit index is still the bit position
  reg [127:0] q = '0;
  always @(posedge clk) q[c] <= 1'b1;
  p_cap: assert property (@(posedge clk) c >= 128 |=> q == $past(q));
  p_cap_in: assert property (@(posedge clk) c == 100 |=> q[100]);

endmodule
