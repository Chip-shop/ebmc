module main(input clk, input bit e, input bit [1:0] a);

  typedef struct packed { logic h; logic l; } st;
  typedef union packed { logic [1:0] v; st s; } un;

  st z;
  un u;
  logic [1:0][0:0] p;
  assign z = a;
  assign u = a;
  assign p = a;

  bit branch;
  always_comb
    if(z) branch = 1; else branch = 0;

  // A packed structure is treated as a vector (1800-2017 7.2.1). It is true
  // if any of its bits is.
  logical_not: assert property (@(posedge clk) (!z) == (a == 0));
  logical_and: assert property (@(posedge clk) (e && z) == (e && a != 0));
  logical_or: assert property (@(posedge clk) (e || z) == (e || a != 0));
  implication: assert property (@(posedge clk) (z -> e) == (a == 0 || e));
  conditional: assert property (@(posedge clk) (z ? 1 : 0) == (a != 0));
  if_statement: assert property (@(posedge clk) branch == (a != 0));
  unknown:
    assert property (@(posedge clk) (1'bx && z) === (a == 0 ? 1'b0 : 1'bx));
  in_sequence: assert property (@(posedge clk) a != 0 |-> z);
  in_property: assert property (@(posedge clk) a == 0 or z);

  packed_union: assert property (@(posedge clk) (!u) == (a == 0));
  packed_array: assert property (@(posedge clk) (!p) == (a == 0));

endmodule
