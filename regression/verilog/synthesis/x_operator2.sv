// x in the result of an operator, as invariants that every engine supports.
module main(input clk, input in);
  reg [3:0] a = 0, b = 0, r = 0;
  wire [3:0] w = {3'b000, in == 1'bx};
  always @(posedge clk) begin
    a <= 4'bxxxx ^ 4'd7;
    b <= 4'bxxxx ^ 4'd7;
    r <= {3'b000, in & 1'bx};
  end
  r_equal: assert property (@(posedge clk) a == b);
  p_reg_known: assert property (@(posedge clk) r[3:1] == 0);
  r_reg_x: assert property (@(posedge clk) r[0] == 0);
  p_wire_known: assert property (@(posedge clk) w[3:1] == 0);
  r_wire_x: assert property (@(posedge clk) w[0] == 0);
endmodule
