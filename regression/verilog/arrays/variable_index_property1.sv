// The netlist uses fresh variables, with constraints, for the value of mem[i]
// and of i / d. The latter is x if d is zero (1800-2017 11.4.3).
module main(input clk, input [1:0] i, input [1:0] d);
  reg [1:0] mem [3:0];
  initial begin
    mem[0] = 0;
    mem[1] = 0;
    mem[2] = 0;
    mem[3] = 0;
  end
  always @(posedge clk) mem[i] <= {1'b0, d[0]};
  wire [1:0] q = i / d;

  p0: assert property (@(posedge clk) mem[i] != 2);
  p1: assert property (@(posedge clk) mem[i] != 1); // fails
  p2: assert property (@(posedge clk) d != 0 |-> q == i / d);
endmodule
