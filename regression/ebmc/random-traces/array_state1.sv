module main(
  input logic clk, write_enable,
  input logic [7:0] data,
  output wire [7:0] first, second
);
  logic [7:0] mem [0:1];

  assign first = mem[0];
  assign second = mem[1];

  always @(posedge clk)
    if (write_enable)
      mem[0] <= data;
endmodule
