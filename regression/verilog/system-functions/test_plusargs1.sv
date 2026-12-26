module main;

  // $test$plusargs depends on the arguments of the simulator
  always assert ($test$plusargs("TESTNAME") == 0);

endmodule
