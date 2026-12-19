module main(input bit clk);
  wire [1:0] a, b;
  alias a[0] = b[1];
  p: assert property (@(posedge clk) a[0] == b[1]);
endmodule
