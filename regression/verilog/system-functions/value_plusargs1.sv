module main;

  reg [31:0] val;

  initial val = 100;

  // $value$plusargs depends on the arguments of the simulator
  always assert ($value$plusargs("SEED=%d", val) == 0);

endmodule
