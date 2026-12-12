`default_nettype none
module main(input wire clk);
  for (genvar i = 0; i < 131073; ++i) begin : g
  end
`ifdef BAD
  wire q = undeclared_name;
`endif
  p: assert property (@(posedge clk) 1'b1);
endmodule
