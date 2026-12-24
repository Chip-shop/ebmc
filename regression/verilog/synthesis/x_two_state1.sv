// Where x counts as 0 or as not true. All properties must be PROVED, except
// for r_*, which must be REFUTED.
module main(input clk, input [1:0] in);

  // two-state variables take 0 for the x bits (1800-2017 6.11.2)
  bit [3:0] b;
  always_comb b = {in, 2'b11} ^ 4'b00x0;
  p_two_state: assert property (@(posedge clk) b[1:0] == 1);

  // a condition with x is not true (1800-2017 12.4)
  logic t1, t2;
  always_comb begin
    if(in[0] & 1'bx) t1 = 1; else t1 = 0;
    if(in[0] | 1'bx) t2 = 1; else t2 = 0;
  end
  p_if_and: assert property (@(posedge clk) t1 == 0);
  p_if_or: assert property (@(posedge clk) t2 == in[0]);
  logic t3;
  always_comb if((^1'b0) ^ 4'bz10x) t3 = 1; else t3 = 0;
  p_if_one: assert property (@(posedge clk) t3 == 1);

  // x in a function result that a property reads
  function automatic logic [1:0] f(input i);
    return {i, i & 1'bx};
  endfunction
  p_function_known: assert property
    (@(posedge clk) (f(in[0]) & 2'b10) == {in[0], 1'b0});
  r_function_x: assert property (@(posedge clk) (f(in[0]) & 2'b01) == 0);

  // initial values
  logic [3:0] i1 = 4'b0011 ^ 4'b00x0;
  p_initial_known: assert property (@(posedge clk) {i1[3:2], i1[0]} == 1);
  r_initial_x: assert property (@(posedge clk) i1[1] == 0);

  // elements of an array, and members of a structure
  logic [3:0] mem [2];
  struct packed { logic [1:0] l; bit [1:0] b; } s;
  always @(posedge clk) begin
    mem[in[0]] <= 4'b0011 ^ 4'b00x0;
    s.l = in ^ 2'b0x;
    s.b = in ^ 2'b0x;
  end
  p_element_known: assert property
    (@(posedge clk) 1 |=> mem[$past(in[0])][0] == 1);
  r_element_x: assert property
    (@(posedge clk) 1 |=> mem[$past(in[0])][1] == 0);
  p_member_known: assert property
    (@(posedge clk) 1 |=> s.l[1] == $past(in[1]) && s.b[0] == 0);
  r_member_x: assert property (@(posedge clk) 1 |=> s.l[0] == 0);

  // a structure parameter with x
  parameter struct packed { logic [2:0] l; bit b; logic k; } P = 5'b1x001;
  logic [2:0] l;
  logic k;
  always_comb begin l = P.l; k = P.k; end
  p_parameter: assert property (@(posedge clk) l[2] && !l[0] && k && P.k);
  r_parameter_x: assert property (@(posedge clk) l[1] == 0);

endmodule
