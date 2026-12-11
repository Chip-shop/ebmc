module main(input clk);
  // 16 clauses over 32 comparisons: edge labels of up to 2^16 products
  reg [1:0] b0 = 0, b1 = 0, b2 = 0, b3 = 0;
  reg [1:0] r0 = 0, r1 = 0, r2 = 0, r3 = 0;
  always @(posedge clk) begin b0 <= b1; b1 <= b2; b2 <= b3; b3 <= b0; end
  p: assert property (@(posedge clk)
    (b0 != r0 || b1 == r1) &&
    (b0 != r1 || b1 == r2) &&
    (b0 != r2 || b1 == r3) &&
    (b0 != r3 || b1 == r0) &&
    (b1 != r0 || b2 == r1) &&
    (b1 != r1 || b2 == r2) &&
    (b1 != r2 || b2 == r3) &&
    (b1 != r3 || b2 == r0) &&
    (b2 != r0 || b3 == r1) &&
    (b2 != r1 || b3 == r2) &&
    (b2 != r2 || b3 == r3) &&
    (b2 != r3 || b3 == r0) &&
    (b3 != r0 || b0 == r1) &&
    (b3 != r1 || b0 == r2) &&
    (b3 != r2 || b0 == r3) &&
    (b3 != r3 || b0 == r0));
endmodule
