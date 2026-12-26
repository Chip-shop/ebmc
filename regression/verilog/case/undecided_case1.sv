// An x/z of a case item can match one that two-valued storage has lost, and
// an explicit x of the case expression only matches the same bit or a wildcard.
module main(input clk, input logic [1:0] in, input bit [1:0] two_state);
  logic a, b, c, d;
  logic [1:0] x;

  always_comb begin
    case(in) 2'b1x: a = 1; default: a = 0; endcase
    casez(in) 2'bx?: b = 1; default: b = 0; endcase
    casez(two_state) 2'bx?: c = 1; 2'b1?: c = 0; default: c = 0; endcase
    x = 2'b1x;
    case(x) 2'b10, 2'b11: d = 0; 2'b1x: d = 1; default: d = 0; endcase
  end

  r_case: assert property (@(posedge clk) a == 0);
  r_casez: assert property (@(posedge clk) b == 0);
  p_two_state: assert property (@(posedge clk) c == 0);
  p_explicit: assert property (@(posedge clk) d == 1);
endmodule
