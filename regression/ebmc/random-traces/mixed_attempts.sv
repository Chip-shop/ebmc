module main(input bit clk, output logic q);
  always_ff @(posedge clk)
    q <= 1'b1;
endmodule
