module main(input logic clk, load, input logic [31:0] x, y);
  logic [31:0] a, b;

  initial a = 0;
  initial b = 0;

  always_ff @(posedge clk)
    if(load) begin
      a <= x < y ? x : y;
      b <= x < y ? y : x;
    end

  p: assert property (@(posedge clk) a <= b);
endmodule
