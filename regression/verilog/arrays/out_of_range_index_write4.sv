module main(input clk, input [2:0] i, input [7:0] d);

  // 1800-2017 7.4.6: a clocked out-of-range write is a no-op
  reg [7:0] mem [0:2];
  initial begin mem[0] = 5; mem[1] = 6; mem[2] = 7; end
  always @(posedge clk) if(i == 4) mem[i] <= d;

  p_keep: assert property (@(posedge clk) mem[0] == 5);
  p_dual: assert property (@(posedge clk) i == 4 |=> mem[0] == $past(d));

endmodule
