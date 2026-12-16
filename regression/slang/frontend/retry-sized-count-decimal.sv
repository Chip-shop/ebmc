module main(input bit clk, rst, a, b, c);
  (* keep *) reg r;
  always @(posedge clk) r <= a;
  p: assert property (@(posedge clk) disable iff (rst) (a [*0:$] ##1 b) |=> c);
endmodule
