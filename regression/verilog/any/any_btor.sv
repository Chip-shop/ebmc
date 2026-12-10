module main(input clk);
`ifdef SEQ
  (* anyseq *) reg [3:0] x;
`else
  (* anyconst *) wire [3:0] x;
`endif
  p0: assert property (x != 4'd5);
endmodule
