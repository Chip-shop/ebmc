// $test$plusargs and $value$plusargs in conditions
// (sv-tests 21.6--test, 21.6--value). Any plusargs may be given, and
// the same query always has the same result.
module main(input clk);
  bit a, b, c = 0;
  int v, n, m;

  initial begin
    if($test$plusargs("TEST")) a = 1; else a = 0;
    b = $test$plusargs("TEST") ? 1 : 0;
    v = 7;
    if($value$plusargs("V=%d", v)) v = 1;

    // break in a branch, which makes the path conditions differ
    n = 0;
    for(int i = 0; i < 4; i++) begin
      if($test$plusargs("X")) break;
      n++;
    end
  end

  always @(posedge clk)
    if($test$plusargs("TEST")) c = 1;

  always @(posedge clk) begin
    m = 0;
    for(int i = 0; i < 4; i++) begin
      if($test$plusargs("X")) break;
      m++;
    end
  end

  p0: assert property (@(posedge clk) a == b);
  p1: assert property (@(posedge clk) v == 7 || v == 1);
  p2: assert property (@(posedge clk) c == 0 || a);
  p3: assert property (@(posedge clk) n == 4 || n == 0);
  p4: assert property (@(posedge clk) ##1 m == n);

  r0: assert property (@(posedge clk) a == 0);
  r1: assert property (@(posedge clk) v == 7);
  r2: assert property (@(posedge clk) c == 0);
  r3: assert property (@(posedge clk) n == 4);
  r4: assert property (@(posedge clk) ##1 m == 4);
endmodule
