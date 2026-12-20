module main(input bit clk, a, b);
  bit q;
  clocking cb @(posedge clk);
    input a, b;
`ifdef DRIVE
    output q;
`else
    input #0 saved = q;
`endif
  endclocking
`ifdef DRIVE
  always @(posedge clk) cb.q <= a;
`else
  always_ff @(posedge clk) q <= a;
  captured: assert property (@(cb) cb.a |=> cb.saved);
  source: assert property (@(posedge clk) cb.b == b);
  independent: assert property (@(cb) cb.a == cb.b);
`endif
endmodule
