// main.safe does not read the child input ports, but they carry constraints
// that rule out its counterexample and hence must be kept: an assumption on
// c.in, or a combinational cycle without a solution through c.back.
module child(input logic [1:0] in, input logic back, output logic out);
`ifdef ASSUME
  lock: assume property (in != 2);
`endif
  assign out = !back;
endmodule

module main(input logic clk);
  logic [1:0] cnt = 0, q = 0;
  logic o;
  always_ff @(posedge clk) cnt <= cnt + 1;
  always_ff @(posedge clk) q <= q + 1;
`ifdef CYCLE
  child c(.in(cnt), .back(o), .out(o));
`else
  child c(.in(cnt), .back(1'b0), .out(o));
`endif
  safe: assert property (@(posedge clk) q != 3);
endmodule
