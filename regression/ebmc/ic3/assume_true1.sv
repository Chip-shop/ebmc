module main(input clk, input inc);

  // no loop within the depth of the witness search
  logic [31:0] cycle = 0;
  always_ff @(posedge clk) cycle <= cycle + 1;

  logic [3:0] n = 0;
  always_ff @(posedge clk) if(inc) n <= n + 1;

  a: assume property (@(posedge clk) 1'b1);
  p: assert property (@(posedge clk) n != 3);

endmodule
