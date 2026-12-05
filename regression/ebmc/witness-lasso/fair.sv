module main(input bit clk, req);
  logic [1:0] c = 0;
  always @(posedge clk) c <= c + 1;
  fair: assume property (@(posedge clk) s_eventually req);
  p: assert property (@(posedge clk) c != 2);
endmodule
