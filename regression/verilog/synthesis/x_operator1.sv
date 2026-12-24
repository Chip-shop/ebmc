// x in the result of an operator. Every such bit is a separate choice, on
// every write. p_* must be PROVED, r_* must be REFUTED.
module main(input clk, input [1:0] in);

  // the same x expression in two variables
  reg [3:0] a, b;
  always @(posedge clk) begin
    a <= 4'bxxxx ^ 4'd7;
    b <= 4'bxxxx ^ 4'd7;
  end
  r_equal: assert property (@(posedge clk) a == b);
  r_next_equal: assert property (@(posedge clk) 1 |=> a == b);
  r_zero: assert property (@(posedge clk) 1 |=> a[0] == 0);
  r_constant: assert property (@(posedge clk) 1 |=> ##1 a == $past(a));

  // an operator next to known bits in a concatenation
  reg [3:0] r;
  wire [3:0] w = {3'b000, in[0] == 1'bx};
  always @(posedge clk) r <= {3'b000, in[0] & 1'bx};
  p_reg_known: assert property (@(posedge clk) 1 |=> r[3:1] == 0);
  r_reg_x: assert property (@(posedge clk) 1 |=> r[0] == 0);
  p_wire_known: assert property (@(posedge clk) w[3:1] == 0);
  r_wire_x: assert property (@(posedge clk) w[0] == 0);

  // a controlling operand, and an addition, where any x gives all x
  reg [3:0] c, d;
  always @(posedge clk) begin
    c <= {in, 2'b11} & 4'b1x0x;
    d <= {in, 2'b11} + 4'b000x;
  end
  p_and_known: assert property (@(posedge clk) 1 |=> c[1] == 0);
  p_and_zero: assert property (@(posedge clk) in == 0 |=> c[3:2] == 0);
  r_and_x: assert property (@(posedge clk) in == 1 |=> c[2] == 0);
  r_sum_x: assert property (@(posedge clk) 1 |=> d[3] == 0);

  // the sign of an arithmetic shift can be x
  reg e;
  always @(posedge clk) e <= (2'sbx0 >>> 2) && in[0];
  p_shift_zero: assert property (@(posedge clk) in == 0 |=> e == 0);
  r_shift_x: assert property (@(posedge clk) in == 1 |=> e == 0);

  // an x condition of ?: with a call in an operand (1800-2017 11.4.11)
  function automatic [1:0] f(input [1:0] i);
    return ~i;
  endfunction
  reg [1:0] g;
  always @(posedge clk) g <= (in[0] ^ 1'bx) ? f(in) : 2'b01;
  p_choice_same: assert property (@(posedge clk) in == 2 |=> g == 1);
  r_choice_x: assert property (@(posedge clk) in == 1 |=> g[1] == 0);

  // a concatenation of one bit
  reg [3:0] h;
  always @(posedge clk) h <= in[1] ? {in[0]} : 4'b00x0;
  p_one_bit: assert property (@(posedge clk) in == 3 |=> h == 1);

endmodule
