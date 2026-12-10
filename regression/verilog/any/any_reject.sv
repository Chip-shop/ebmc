module sub(output [3:0] o);
  assign o = 4'd1;
endmodule

module child(ref [3:0] r, input clk);
  always_ff @(posedge clk) r <= r + 1;
endmodule

module main(input clk);
`ifdef INIT_DECL
  (* anyconst *) reg [3:0] x = 4'd0;
`elsif INIT_BLOCK
  (* anyseq *) reg [3:0] x;
  initial x = 4'd0;
`elsif CONTINUOUS
  (* anyconst *) wire [3:0] x;
  assign x = 4'd1;
`elsif REF
  (* anyconst *) bit [3:0] x;
  child c(x, clk);
`else
  (* anyseq *) wire [3:0] x;
  sub s(.o(x));
`endif
  p0: assert property (@(posedge clk) x != 4'd5);
endmodule
