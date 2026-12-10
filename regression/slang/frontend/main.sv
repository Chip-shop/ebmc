module main(input wire clk, data);
  wire y;
  assign y = data;
`ifdef LEGACY
  logic ignored;
  always @(posedge clk) ignored <= data;
`endif
  check_y: assert property (@(posedge clk) y == data);
endmodule
