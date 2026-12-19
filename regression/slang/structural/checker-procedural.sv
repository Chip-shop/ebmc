checker check_input(input bit clk, d);
  assert property (@(posedge clk) d);
endchecker
module main(input bit clk, d);
  always @(posedge clk) begin
    check_input c(clk, d);
  end
endmodule
