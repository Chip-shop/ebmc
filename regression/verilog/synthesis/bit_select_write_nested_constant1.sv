// a constant 32-bit index past the width of a packed element writes nothing
module main(input clk, input bit [1:0] a);
  bit [2:0][127:0] p = '0;
  always @(posedge clk) begin
    bit [31:0] i;
    i = 32'h80000000;
    p[a][i] <= 1'b1;
  end
  p_keep: assert property (@(posedge clk) p == '0);
endmodule
