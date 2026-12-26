// An ignored system task still evaluates its arguments, which can write.
module main(input clk);
  int v, o;
  function int write(input int value);
    o = value;
    return value;
  endfunction

  initial begin
    v = 7;
    $display("%0d", $value$plusargs("V=%d", v));
    o = 0;
    $display("%0d", write(5));
  end

  r_plusarg: assert property (@(posedge clk) v == 7);
  p_function: assert property (@(posedge clk) o == 5);
endmodule
