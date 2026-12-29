module main(input [3:0] i);
  // a[1] = 4'h5, a[0] = 4'hA
  wire [1:0][3:0] a = 8'h5A;
  // b[-2] = 4'hA, b[-1] = 4'h5, b[0] = 4'hC, b[1] = 4'h3
  wire [-2:1][3:0] b = 16'hA5C3;
  wire [3:0] m [0:7];
  for(genvar k = 0; k < 8; k++) assign m[k] = k + 1;

  // The indices are part-selects at a constant position.
  wire [3:0] ra = a[i[2 +: 1]];
  wire [3:0] rb = b[$signed(i[1 +: 2])];
  wire [3:0] rm = m[i[1 +: 2]];

  // one bit, zero-extended to the internal index
  p_packed: assert property (ra == (i[2] ? 4'h5 : 4'hA));
  // signed, sign-extended: 2'b10 is -2 and 2'b11 is -1
  p_signed: assert property (
    rb == (i[2:1] == 2 ? 4'hA : i[2:1] == 3 ? 4'h5 : i[2:1] == 0 ? 4'hC : 4'h3));
  // unsigned and narrower than the address of the array
  p_unpacked: assert property (rm == i[2:1] + 1);

  // each of these elements is reachable
  bad_packed: assert property (ra != 4'h5);
  bad_signed: assert property (rb != 4'hA);
  bad_unpacked: assert property (rm != 4);
endmodule
