module main(input [4:0] i);

  typedef struct packed { logic [1:0] a; logic [2:0] b; } in_t;
  typedef struct packed { in_t x; logic [2:0] y; } st_t;
  union packed { logic [7:0] raw; st_t st; } u;
  logic [7:0] o;

  // the whole union, after a member that is itself a struct
  always_comb begin
    u = 0;
    u.st.x = i;
    o = u;
  end

  p0: assert final (o == {i, 3'b0});

endmodule
