// The command line does not change (1800-2017 21.6): the same query has the
// same result, in every process, module instance, function and cycle.
module sub(input clk);
  bit [7:0] k;
  initial begin k = 1; $value$plusargs("V=%d", k); end
endmodule

module main(input clk);
  bit a, b, c;
  bit [7:0] x, y, r;
  logic [7:0] w;

  sub s(clk);

  function automatic bit [7:0] read(input bit [7:0] value);
    bit [7:0] result;
    result = value;
    void'($value$plusargs("V=%d", result));
    return result;
  endfunction

  initial begin
    a = $test$plusargs("FLAG");
    b = $test$plusargs("FLAG");
    x = 1;
    c = $value$plusargs("V=%d", x);
    if(!$value$plusargs("V=%d", y)) y = 1;
    w = 1;
    $value$plusargs("V=%d", w);
    r = read(1);
  end

  always @(posedge clk) void'($value$plusargs("V=%d", y));

  p_test: assert property (@(posedge clk) a == b);
  p_now: assert property (@(posedge clk) ($test$plusargs("FLAG") != 0) == a);
  p_value: assert property (@(posedge clk) x == y && r == x && s.k == x);
  p_found: assert property (@(posedge clk) c || x == 1);
  r_test: assert property (@(posedge clk) a == 0);
  r_value: assert property (@(posedge clk) x == 1);
  // +V=x
  i_unknown: assert property (@(posedge clk) w !== 'x);
endmodule
