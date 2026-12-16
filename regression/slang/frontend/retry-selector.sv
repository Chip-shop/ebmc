module main(input wire clk, input wire stop, a);
  (* keep *) wire retained = a;
  // an unsafe nested selector still stops the retry
  bound: assert property (@(posedge clk) accept_on (stop) nexttime[1+2] a);
endmodule
