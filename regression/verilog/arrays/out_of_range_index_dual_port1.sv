module main(input clk, input [2:0] a, b, input [1:0] c, e, input [7:0] da, db);

  // two same-clock write ports; 3-bit addresses for 3 words are range-guarded
  reg [7:0] mem [0:2];
  initial begin mem[0] = 0; mem[1] = 0; mem[2] = 0; end
  always @(posedge clk) mem[a] <= da;
  always @(posedge clk) mem[b] <= db;

  p_both: assert property (@(posedge clk) a == 0 && b == 1
    |=> mem[0] == $past(da) && mem[1] == $past(db));
  p_one: assert property (@(posedge clk) a == 4 && b == 1
    |=> mem[0] == $past(mem[0]) && mem[1] == $past(db) &&
        mem[2] == $past(mem[2]));

  // control: 2-bit addresses for 4 words need no guard
  reg [7:0] ctl [0:3];
  initial begin ctl[0] = 0; ctl[1] = 0; ctl[2] = 0; ctl[3] = 0; end
  always @(posedge clk) ctl[c] <= da;
  always @(posedge clk) ctl[e] <= db;

  p_ctl: assert property (@(posedge clk) c == 0 && e == 1
    |=> ctl[0] == $past(da) && ctl[1] == $past(db));

endmodule
