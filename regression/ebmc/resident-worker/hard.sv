// 18446744073709551557 is prime: refuting a factorization takes long
module hard(input clk, input [63:0] a, b);
  p_prime: assert property (@(posedge clk)
    {64'd0, a} * {64'd0, b} != 128'd18446744073709551557 ||
    a == 64'd1 || b == 64'd1);
  p_easy: assert property (@(posedge clk) a != b || a == b);
endmodule
