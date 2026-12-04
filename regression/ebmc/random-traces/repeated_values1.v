module main(input clk, input [1:0] a);

  reg [1:0] y;

  always @(posedge clk)
    y <= a;

endmodule
