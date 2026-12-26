// A stored z is a wildcard of casez, and a stored x or z one of casex, in the
// case expression as well as in the items (1800-2017 12.5.1). Two-valued
// storage has lost it.
module main(input clk, input en, input logic [1:0] in);
  logic q = 1'bz;
  logic [1:0] x = 2'bx1, z = 2'bzz, k = 2'b01, b;
  wire [1:0] bus = en ? in : 2'bzz;
  logic q0, q1, x0, x1, t0, t1, i0, i1, k0, d0, d1, b0, b1;

  always_comb begin
    casez(q) 1'b0: q0 = 1; default: q0 = 0; endcase
    casez(q) 1'b1: q1 = 1; default: q1 = 0; endcase
    casex(x) 2'b01: x0 = 1; default: x0 = 0; endcase
    casex(x) 2'b11: x1 = 1; default: x1 = 0; endcase
    casez(bus) 2'b00: t0 = 1; default: t0 = 0; endcase
    casez(bus) 2'b11: t1 = 1; default: t1 = 0; endcase
    casez(2'b00) z: i0 = 1; default: i0 = 0; endcase
    casez(2'b11) z: i1 = 1; default: i1 = 0; endcase
    b = 2'b1z;
    casez(b) 2'b10: b0 = 1; default: b0 = 0; endcase
    casez(b) 2'b11: b1 = 1; default: b1 = 0; endcase
    casez(k) 2'b00: k0 = 1; default: k0 = 0; endcase
    casez(in) 2'b0?: d0 = 1; default: d0 = 0; endcase
    casez(in) 2'b1?: d1 = 1; default: d1 = 0; endcase
  end

  r_casez: assert property (@(posedge clk) !(q0 && q1));
  r_casex: assert property (@(posedge clk) !(x0 && x1));
  r_net: assert property (@(posedge clk) !(t0 && t1));
  r_item: assert property (@(posedge clk) !(i0 && i1));
  p_blocking: assert property (@(posedge clk) b0 && b1);
  // there is no z
  p_known: assert property (@(posedge clk) !k0);
  p_input: assert property (@(posedge clk) d0 != d1);
endmodule
