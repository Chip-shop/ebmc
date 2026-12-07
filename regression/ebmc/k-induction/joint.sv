module main(input clk);
  bit a = 0, b = 0;
  bit [1:0] count = 0;
  always_ff @(posedge clk) begin
    a <= b;
    b <= a;
    count <= count + 1;
  end

  a_zero: assert property (!a);
  b_zero: assert property (!b);
  before_three: assert property (count != 3);
  before_two: assert property (count < 2);
  base_fails: assert property (a);
  independent: assert property (a == b);
endmodule
