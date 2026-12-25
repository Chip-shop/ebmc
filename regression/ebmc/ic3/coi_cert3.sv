module child(input [2:0] a);
endmodule

module main(input clk, input [2:0] i0, i1);
  // two reads of the same element, whose constraints have the same structure
  logic [2:0] mem [0:3];
  logic [2:0] r0, r1;
  wire [2:0] w1 = i0 + (2'bx0 | r1);
  wire [2:0] c0, c1;
  child ch0(i1 > w1 ? mem[i0[1:0]] : i1);
  child ch1({1'b0, c0 == w1});
  p0: assert property (@(posedge clk) (c0 | mem[i0[1:0]]) == c1 + 2'bx0);
endmodule
