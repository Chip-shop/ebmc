module main(input clk);

  reg [7:0] a [0:1];
  reg [7:0] r;
  reg [0:0] i;

  initial begin
    a[0] = 10;
    a[1] = 20;
    r = 0;
    i = 1;
  end

  always @(posedge clk) begin
    // A nonblocking assignment to a[0]. Its update commits only in
    // the NBA region (1800-2017 4.9.3), so it is not visible to the
    // blocking assignments and reads that follow in this block.
    a[0] <= 99;
    // With i == 1 the blocking write touches only a[1].
    a[i] = 7;
    r = a[0];
  end

  // The blocking read sees 10 on the first edge and 99 thereafter.
  p0: assert property (@(posedge clk) ##1 r == $past(a[0]));
  p1: assert property (@(posedge clk) ##1 a[1] == 7);
  p2: assert property (@(posedge clk) ##1 a[0] == 99);

endmodule
