module main(input clk);

  // count up
  reg [7:0] counter = 0;

  always_ff @(posedge clk)
    counter++;

  // The disable condition is read after the clock edge, the body before it
  // (1800-2017 16.12). Expected to fail in the initial state.
  p0: assert property (@(posedge clk) disable iff (counter == 0) counter != 0);

  // expected to pass vacuously
  p1: assert property (@(posedge clk) disable iff (1) 0);

  // expected to fail when counter reaches 1
  p2: assert property (@(posedge clk) disable iff (counter == 1) counter == 0);

endmodule
