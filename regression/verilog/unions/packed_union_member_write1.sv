module main(input [1:0] i, input [3:0] v);

  typedef struct packed { logic [3:0] hi, lo; } struct_t;
  typedef union packed { logic [7:0] raw; struct_t st; } union_t;

  union_t un, ar [0:3];

  always_comb begin
    un = 8'h00;
    un.st.lo[i] = 1;
    for(int j = 0; j < 4; j++)
      ar[j] = 8'h00;
    ar[i].st.hi = v;
  end

  p0: assert final (un.raw == 8'h01 << i);
  p1: assert final (ar[i].raw == {v, 4'h0});

endmodule
