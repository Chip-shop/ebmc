// Two calls of an automatic function in one cycle do not share its local:
// the initializer runs on each call (1800-2017 6.21).
module main(input wire clk, input int a);
  function automatic int f(int a);
    int x = a;
    return x;
  endfunction
  wire [31:0] first = f(a);
  wire [31:0] second = f(~a);
  identity: assert property (@(posedge clk) first == a);
  independent: assert property (@(posedge clk) second == ~a);
  distinct: assert property (@(posedge clk) first != second);
  changing: assert property (@(posedge clk) ##1 $stable(first));

  // An old-style port redeclared by a data declaration keeps its argument.
  function automatic integer g;
    input value;
    integer value;
    g = value;
  endfunction
  wire [31:0] third = g(a);
  oldstyle: assert property (@(posedge clk) third == a);

  // An explicitly automatic local of a static function is automatic too.
  function int h(int v);
    automatic int x = v;
    return x;
  endfunction
  wire [31:0] fourth = h(a);
  explicit_automatic: assert property (@(posedge clk) fourth == a);
endmodule
