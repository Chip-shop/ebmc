// An operator or a case statement reads the exact x of a blocking assignment.
module main(input clk);
  function automatic logic fx(); fx = 1'bx; endfunction
  logic y, h1, h2;
  logic [3:0] z, m1, m2;

  always_comb begin
    y = 1'bx;
    m1 = y ? 4'b1110 : 4'b0001;
    m2 = fx() ? 4'b1110 : 4'b0001;
    z = 4'bx01x;
    case(z) 4'bx01x: h1 = 1; default: h1 = 0; endcase
    casex(z) 4'b0010: h2 = 1; default: h2 = 0; endcase
  end

  p_case: assert property (@(posedge clk) h1);
  p_casex: assert property (@(posedge clk) h2);
  r_merged: assert property (@(posedge clk) m1 != 4'b0110);
  r_function: assert property (@(posedge clk) m2 != 4'b0110);
endmodule
