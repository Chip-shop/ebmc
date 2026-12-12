module main(input wire clk, data);
  wire y;
  assign y = data;
`ifdef ATTRIBUTE
  (* keep *) wire retained = data;
`elsif PROCEDURAL_LOOP
  logic ignored;
  always @(posedge clk)
    for(int i = 0; i < 1; i++)
      ignored <= data;
`endif
  check_y: assert property (@(posedge clk) y == data);
endmodule
