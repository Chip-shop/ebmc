// A packed matrix driven through an output port is defined element by
// element; the cut removes all eight element definitions.
module producer(output logic [7:0][11:0] v);
  assign v = '0;
endmodule

module matrix(input clk);
  logic [7:0][11:0] m;
  producer u(m);
  p_zero: assert property (@(posedge clk) m[3] == 12'd0);
endmodule
