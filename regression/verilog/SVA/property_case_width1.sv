module main(input clk, input [1:0] a, input signed [1:0] s);

  // The case expression and all items have the width of the widest of these
  // (1800-2017 16.12.16, 12.5).
  wide_item: assert property (@(posedge clk)
    case(~a) 8'hff: a == 0; default: a != 0; endcase);

  narrow_item: assert property (@(posedge clk)
    case(8'hfe) ~a: a == 1; default: a != 1; endcase);

  // ~a and 2'd3 are extended to the width of the other item
  two_items: assert property (@(posedge clk)
    case(~a) 2'd3: 0; 8'hff: a == 0; default: a != 0; endcase);

  // one unsigned item makes all of them unsigned
  unsigned_item: assert property (@(posedge clk)
    case(s) 4'shf: 0; 4'd3: s == -1; default: s != -1; endcase);

endmodule
