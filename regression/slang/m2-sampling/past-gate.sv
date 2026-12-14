module main(input wire clk, g, input bit d);
  guard: assume property (@(posedge clk) $past(d,1,g));
  check: assert property (@(posedge clk) d);
  independent: assert property (@(posedge clk) d || !d);
endmodule
