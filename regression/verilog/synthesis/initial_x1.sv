// An x or z that an initial value leaves in a variable is an arbitrary value.
module sub(input clk);
  logic [3:0] q = 4'b1x0z;
endmodule

module main(input clk);
  typedef struct packed { logic [1:0] h, l; } pair_t;

  logic r = 1'bx, s, y;
  logic [3:0] partial, mem [2] = '{4'b0000, 4'bzzzz};
  pair_t pair;
  bit [1:0] two_state = 2'bx1;
  sub sub(clk);

  initial begin
    s = 1'bz;
    y = 1'bx;
    partial = 4'b1010;
    partial[2] = 1'bx;
    pair.h = 2'b01;
    pair.l = 2'bxx;
  end

  always_ff @(posedge clk) begin
    s <= s;
    if(s) y <= 1'b1;
  end

  r_r: assert property (@(posedge clk) r == 0);
  r_s: assert property (@(posedge clk) s == 1);
  r_y: assert property (@(posedge clk) y == 0);
  r_partial: assert property (@(posedge clk) partial == 4'b1010);
  p_partial: assert property (@(posedge clk) (partial | 4'b0100) == 4'b1110);
  r_mem: assert property (@(posedge clk) mem[1] == 0);
  r_pair: assert property (@(posedge clk) pair == 4'b0100);
  p_pair: assert property (@(posedge clk) pair.h == 2'b01);
  r_sub: assert property (@(posedge clk) sub.q == 4'b1000);
  p_two_state: assert property (@(posedge clk) two_state == 2'b01);
endmodule
