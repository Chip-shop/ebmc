// An asynchronous-reset child next to a history property, either in the top
// module or (SIBLING) in a sibling instance: the property gap sends the whole
// design to native whatever the order (CHILD_LAST: the child's definition
// comes last and, with SIBLING, the sibling is instantiated first, so its
// property gap is recorded before the reset process is lowered). No native
// verdict is lost.
`ifndef CHILD_LAST
module child(input clk, rst, a, output reg b);
  always_ff @(posedge clk or posedge rst) if (rst) b <= 0; else b <= a;
endmodule
`endif
module sibling(input clk, a, b);
  p: assert property(@(posedge clk) b |-> $past(a));
endmodule
module main(input clk, rst, a);
  wire b;
`ifdef SIBLING
`ifdef CHILD_LAST
  sibling s(.clk(clk), .a(a), .b(b));
`endif
`endif
  child c(.clk(clk), .rst(rst), .a(a), .b(b));
`ifdef SIBLING
`ifndef CHILD_LAST
  sibling s(.clk(clk), .a(a), .b(b));
`endif
`else
  p: assert property(@(posedge clk) b |-> $past(a));
`endif
endmodule
`ifdef CHILD_LAST
module child(input clk, rst, a, output reg b);
  always_ff @(posedge clk or posedge rst) if (rst) b <= 0; else b <= a;
endmodule
`endif
