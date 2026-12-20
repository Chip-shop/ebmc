primitive sparse(y, d);
  output y;
  input d;
  table
    1 : 1;
  endtable
endprimitive
module main(input bit clk, input logic [3:0] a, input bit [2:0] i, input bit d);
  typedef enum logic [2:0] {A = 1, B = 3} e_t;
  e_t e;
  bit x, z, u;
  wire l;
  sparse ub(u, d);
  sparse ul(l, d);
  bit [3:0] q, r;
  bit [1:0] sl;
  logic xx;
  logic [3:0] qq;
  always_comb begin
    x = a[i];
    z = a / 0;
    q = a / i;
    r = a % i;
    sl = a[i +: 2];
    e = e_t'(i);
    xx = a[i];
    qq = a / 0;
  end
  sel: assert property (@(posedge clk) i > 3 |-> !bit'(a[i]) && !x && sl == 0);
  part: assert property (@(posedge clk) i == 3 |-> sl == {1'b0,a[3]});
  div: assert property (@(posedge clk) !bit'(a / 0) && !z);
  mod: assert property (@(posedge clk) i == 0 |-> q == 0 && r == 0);
  inv: assert property (@(posedge clk) i == 7 |-> !bit'(e.next()) && !bit'(e.prev()));
  udp: assert property (@(posedge clk) u == d && bit'(l) == d);

  valid: assert property (@(posedge clk) i < 4 |-> x == a[i]);
  divide: assert property (@(posedge clk) i != 0 |-> q == a / i && r == a % i);
  free_sel: assert property (@(posedge clk) i > 3 |-> !xx);
  free_div: assert property (@(posedge clk) qq == 0);
  free_one: assert property (@(posedge clk) i > 3 |-> xx);
  free_nonzero: assert property (@(posedge clk) qq != 0);
  free_udp: assert property (@(posedge clk) l == d);
endmodule
