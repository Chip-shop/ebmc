module main(input clk, input [3:0] a, input [1:0] g);

  function automatic bit [7:0] f(input logic [3:0] p, input logic [3:0] o);
    logic [3:0] l;
    l = 4'b1011;
    for(int i = 0; i < 4; i++) begin
      if(o == i)
        continue;
      l = l + o;
    end
    if(o ? p : l)
      l[2] = l;
    return l;
  endfunction

  // The argument is x if g is zero.
  wire [7:0] y = f(a, 2'b10 / g);

  // a condition that is x is not true, and x becomes 0 in the result
  p0: assert property (@(posedge clk) g == 0 |-> y == 0);
  p1: assert property (@(posedge clk) g == 1 |-> y[1:0] == 2'b01);
  p2: assert property (@(posedge clk) g == 1 |-> y == 1);

  // A four-state result keeps its x, which is any value in the net.
  function automatic logic h(input logic [3:0] p, input logic [3:0] o);
    logic [3:0] l;
    l = 4'b0010;
    for(int i = 0; i < 4; i++) begin
      if(o == i)
        continue;
      l = l + 1'b1;
    end
    if(l[p[1:0]])
      l[1] = 1'b0;
    return (4'bxxx1 * l) ~^ (l * o);
  endfunction

  wire z = h(a, g);

  p3: assert property (@(posedge clk) z == 0);
  p4: assert property (@(posedge clk) z == 1);

endmodule
