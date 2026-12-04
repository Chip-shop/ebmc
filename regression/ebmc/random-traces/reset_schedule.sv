module main(input bit clk, rst, input bit [3:0] d, output logic [3:0] q);
  wire reset_alias = rst;
  always_ff @(posedge clk)
    if (reset_alias)
      q <= 4'ha;
    else
      q <= d;
endmodule
