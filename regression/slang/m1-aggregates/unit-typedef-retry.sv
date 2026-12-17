// A compilation-unit typedef next to a followed-by property: the design is
// retried as before, and the retry screen still refuses followed-by.
typedef logic [1:0] pair_t;
module main(input bit clk, a);
  pair_t r = 0;
  always @(posedge clk) r <= {r[0], a};
  ok: assert property (@(posedge clk) r[0] == r[0]);
  fb: assert property (@(posedge clk) a #-# r[0] == a);
endmodule
