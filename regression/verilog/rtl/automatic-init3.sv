// The elements of an automatic array of structs mixing two- and
// four-state members have no default here: fail closed.
module main(input clk, input [7:0] a);
  typedef struct { int i; logic [7:0] l; } mixed_t;
  int y;
  always_comb begin
    automatic mixed_t m [2];
    y = m[0].i;
  end
  p: assert property (@(posedge clk) y == 0);
endmodule
