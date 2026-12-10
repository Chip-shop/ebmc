module main(input clk);
`ifdef ARRAY
  (* anyconst *) reg [3:0] a [0:1];
  p0: assert property (@(posedge clk) a[0] == a[0]);
`else
  (* anyseq *) wire [3:0] w = 4'd1;
  p0: assert property (@(posedge clk) w == 4'd1);
`endif
endmodule
