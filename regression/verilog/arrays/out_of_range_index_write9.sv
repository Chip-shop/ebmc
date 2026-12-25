module main(input [4:0] in);

  typedef struct packed {
    logic [2:0] a;
    logic [1:0][4:0] b;
    logic [2:0] c;
  } struct_t;

  struct_t s;
  logic [1:0][1:0][4:0] m;

  // The writes with j=2 and j=3 are out of range and must not change
  // the neighbors, 1800-2017 7.4.6 and 11.5.1.
  always_comb begin
    s.a = 4;
    s.c = 2;
    m[1] = 10'h48;
    for(int j = 0; j < 4; j++) begin
      s.b[j] = in;
      m[0][j] = in;
    end
  end

  p0: assert final (s.a == 4 && s.c == 2);
  p1: assert final (s.b == {in, in});
  p2: assert final (m[0] == {in, in});
  p3: assert final (m[1] == 10'h48);

endmodule
