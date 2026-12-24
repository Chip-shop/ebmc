module main(input clk, input other, input seed, input en);
  // Outside the cone of influence of p0. The read yields constraints.
  reg [1:0] detached, mem [1:0];
  always @(posedge clk) detached <= mem[other];

  // two latches that differ initially, which is not a reset value
  reg a, b;
  initial begin a = seed; b = !seed; end
  always @(posedge clk) begin a <= b; b <= a; end

  // $time is nondeterministic
  reg [1:0] cnt;
  initial cnt = 0;
  always @(posedge clk)
    if(en && $time != 5) cnt <= cnt + 1;

  assume property (@(posedge clk) !(en && cnt == 2));
  p0: assert property (@(posedge clk) a != b && cnt != 3);
endmodule
