module main;
  // $signed and $unsigned of an expression with x, 1800-2017 11.7
  initial begin
    p1: assert($isunknown($signed(1'bx)));
    p2: assert($signed(2'b1x) === 2'sb1x);
    p3: assert($unsigned(4'sbx01) === 4'bxx01);
  end
  wire signed [3:0] w = $signed(2'b1x);
  p4: assert final (w[3:1] == 3'b111);
  p5: assert final (w[0] == 0);
endmodule
