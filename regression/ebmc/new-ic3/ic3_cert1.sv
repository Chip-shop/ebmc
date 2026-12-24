module main(input clk, input en);
  // clauses that hold in all reset states
  reg [2:0] cnt;
  initial cnt = 0;
  always @(posedge clk) if(en && cnt != 5) cnt <= cnt + 1;
  p0: assert property (@(posedge clk) cnt <= 5);

  // a relation that only an assumption establishes
  reg first, a, b;
  initial first = 1;
  always @(posedge clk) begin
    first <= 0;
    a <= b;
    b <= a;
  end
  assume property (@(posedge clk) first |-> a != b);
  p1: assert property (@(posedge clk) a != b);

  // no certificate
  p2: assert property (@(posedge clk) cnt != 3);
  c0: cover property (@(posedge clk) cnt == 7);
endmodule
