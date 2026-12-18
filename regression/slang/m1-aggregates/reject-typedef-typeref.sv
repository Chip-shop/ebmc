module main(input bit clk, input logic [7:0] x);
  typedef type(x) t_t;
  t_t v;
  always @(posedge clk) v <= x;
  p: assert property (@(posedge clk) v == v);
endmodule
