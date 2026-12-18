module main(input bit clk, a);
  typedef struct s_t;
  typedef struct packed { logic x; } s_t;
  s_t v;
  always @(posedge clk) v.x <= a;
  p: assert property (@(posedge clk) v.x == v.x);
endmodule
