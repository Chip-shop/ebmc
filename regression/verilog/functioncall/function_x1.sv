// Explicit x that a function, a task or a blocking assignment yields is
// unknown in the expressions that read it (1800-2017 6.3.1, 11.4).
// r_* must be REFUTED: a simulator gives x. p_* must be PROVED.
module main(input clk, input [3:0] a, input c);
  typedef struct packed { logic [1:0] l; bit [1:0] b; } s_t;
  function automatic logic [3:0] fx(); fx = 4'bx01x; endfunction
  function automatic logic [3:0] fz(); return 4'bz; endfunction
  function automatic logic [3:0] fc(input s); if (s) fc = 2; else fc = 'x; endfunction
  function automatic logic [3:0] fid(input logic [3:0] v); fid = v; endfunction
  function automatic logic [3:0] fop(input logic [3:0] v); fop = v & 4'bxx01; endfunction
  function automatic s_t fs(); fs = 4'bxxxx; endfunction
  function automatic bit [3:0] fb(); fb = 4'bx01x; endfunction
  function automatic logic fif(); logic x; x = 1'bx; if (x) fif = 0; else fif = 1; endfunction

  r_fun:    assert property (@(posedge clk) fx() == 2);
  r_not:    assert property (@(posedge clk) !(fx() != 2));
  r_z:      assert property (@(posedge clk) fz() == 0);
  r_merge:  assert property (@(posedge clk) fc(c) == 2 || fc(c) == 0);
  r_arg:    assert property (@(posedge clk) fid(4'bx01x) == 2);
  r_op:     assert property (@(posedge clk) fop(a) <= 1);
  r_struct: assert property (@(posedge clk) fs() == 0);
  // a packed struct is four-state as a whole (1800-2017 7.2.1)
  r_field:  assert property (@(posedge clk) (fs() & 3) == 0);
  r_index:  assert property (@(posedge clk) a[fx()] == a[2]);
  r_tern:   assert property (@(posedge clk) (fx() == 2 ? 1 : 0) == 1);
  r_past:   assert property (@(posedge clk) ##1 $past(fx()) == 2);

  // read in a process, in the property, or in a register
  logic v, k;
  always_comb begin
    logic [3:0] t;
    t = 4'bx01x;
    v = t == 2;
    r_imm: assert (t == 2);
    case (t[3]) 0: k = 1; default: k = 0; endcase
  end
  logic q = 1;
  always_ff @(posedge clk) q <= fx() == 2;
  r_comb: assert property (@(posedge clk) v);
  r_case: assert property (@(posedge clk) k);
  r_ff:   assert property (@(posedge clk) q);

  // the known bits, two-state conversion, and an x condition of an if
  p_known:  assert property (@(posedge clk) (fx() & 6) == 2);
  p_branch: assert property (@(posedge clk) c |-> fc(c) == 2);
  p_bit:    assert property (@(posedge clk) fb() == 2);
  p_ones:   assert property (@(posedge clk) $countones(fx()) == 1);
  p_if:     assert property (@(posedge clk) fif());

  // a function that releases a net still does
  function automatic logic [3:0] drive(input e, input [3:0] d); drive = e ? d : 4'bz; endfunction
  wire [3:0] bus;
  assign bus = drive(c, a);
  assign bus = drive(!c, ~a);
  p_bus: assert property (@(posedge clk) bus == (c ? a : ~a));
endmodule
