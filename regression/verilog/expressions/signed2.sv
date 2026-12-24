module main;

  // 1800-2017 5.7.1: the s designator does not affect the bit pattern, only
  // its interpretation. Unsized literals are padded to 32 bits with zeros.

  // base 2
  pA0: assert final ('sb1 == 1);
  pA1: assert final ('sb01 == 1);
  pA2: assert final ('sb1x === 32'b1x);
  pA3: assert final ($bits('sb1) == 32);
  pA4: assert final ('sb11 == 3);
  pA5: assert final (4'sb111 == 7);
  pA6: assert final ($bits(4'sb111) == 4);

  // base 8
  pB0: assert final ('so7 == 7);
  pB1: assert final ('so1 == 1);
  pB2: assert final ('so7x === 32'o7x);
  pB3: assert final ($bits('so1) == 32);
  pB4: assert final ('so77 == 63);
  pB5: assert final (4'so7 == 7);
  pB6: assert final ($bits(4'so7) == 4);

  // base 16
  pC0: assert final ('shf == 15);
  pC1: assert final ('sh1 == 1);
  pC2: assert final ('shfx === 32'hfx);
  pC3: assert final ($bits('sh1) == 32);
  pC4: assert final ('shff == 255);
  pC5: assert final (8'shf == 15);
  pC6: assert final ($bits(8'shf) == 8);

  // The leading bit is x: pad with x
  pD0: assert final ('sbx1 === 32'bx1);
  pD1: assert final (('shx0 | 40'sd0) === 40'hx0);

  // Bit 31 is the sign, which is extended in signed contexts only (11.8.2)
  wire signed [7:0] w8 = 'sh8;
  wire [39:0] w40 = 'sh8, w40_sign = 'sh8000_0000;
  pE0: assert final (w8 == 8 && 'sh80 == 128 && -'sh8 == -8);
  pE1: assert final (w40 == 8 && w40_sign == 40'hff_8000_0000);
  pE2: assert final ('sh8000_0000 < 0 && 'shffff_ffff == -1);
  pE3: assert final ('sh8000_0000 + 40'sd0 == -40'sh80000000);
  pE4: assert final ('sh8000_0000 + 40'd0 == 40'h00_8000_0000);

endmodule
