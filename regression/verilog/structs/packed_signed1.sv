module main(input [3:0] in);

  // The signing applies to the packed struct, union or array as a whole,
  // 1800-2017 7.2.1 and 7.4.1.
  typedef struct packed signed { logic [1:0] a, b; } struct_t;
  typedef union packed signed { logic [3:0] raw; struct_t st; } union_t;

  struct_t st;
  union_t un;
  logic signed [1:0][1:0] ar;

  assign st = in;
  assign un = in;
  assign ar = in;

  wire [7:0] st_extended = st, un_extended = un, ar_extended = ar;
  wire [7:0] element = ar[0];

  p0: assert final (st_extended == {{4{in[3]}}, in});
  p1: assert final (un_extended == {{4{in[3]}}, in});
  p2: assert final (ar_extended == {{4{in[3]}}, in});
  p3: assert final ((st < 4'sd1) == ($signed(in) < 4'sd1));
  // the elements are unsigned
  p4: assert final (element == in[1:0]);
  // an argument of $signed may be a packed array
  p5: assert final ($signed(ar) == $signed(in));

endmodule
