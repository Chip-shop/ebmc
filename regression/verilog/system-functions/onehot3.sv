module main(input clk, input s);

  // Bits that are x or z do not count as ones (1800-2017 20.9).
  function automatic bit two_values(input bit s);
    logic [3:0] l = 4'bxzxx;
    if(s) l = 4'bxxxx;
    return $onehot0(l) && !$onehot(l);
  endfunction

  function automatic bit [3:0] constant_value();
    logic [3:0] l = 4'b1zxx;
    return {$onehot0(l), $onehot(l)};
  endfunction

  p0: assert property (@(posedge clk) two_values(s));
  p1: assert property (@(posedge clk) constant_value() == 4'b0011);

endmodule
