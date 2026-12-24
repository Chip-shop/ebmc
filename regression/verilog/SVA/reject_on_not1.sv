module main(input clk);

  reg a = 0, r = 0;

  // The negation of a property that is already in negation normal form.
  a0: assert property (@(posedge clk) reject_on (r) not (a |=> !a));
  a1: assert property (@(posedge clk) reject_on (r) not not (a |=> !a));

endmodule
