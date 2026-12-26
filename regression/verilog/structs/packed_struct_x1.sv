// A packed struct with a four-state member is four-state as a whole, and keeps
// x in its two-state members (1800-2017 7.2.1).
module main(input clk);
  typedef struct packed { logic [1:0] h; bit [1:0] l; } mixed_t;
  typedef struct packed { bit [1:0] h, l; } two_state_t;
  mixed_t whole, member, nested[2];
  two_state_t two_state;

  initial begin
    whole = 4'b01xx;
    member = 0;
    member.l = 2'bxx;
    two_state = 4'b01xx;
    nested[1] = 4'b01xx;
  end

  function automatic bit [1:0] uninitialized();
    mixed_t m;
    return {2{m.l === 2'bxx}};
  endfunction

  wire [3:0] bits = whole;

  r_whole: assert property (@(posedge clk) bits == 4'b0100);
  p_known: assert property (@(posedge clk) bits[3:2] == 2'b01);
  p_member: assert property (@(posedge clk) member == 0);
  p_member_x: assert property (@(posedge clk) member.l !== 2'bxx);
  p_two_state: assert property (@(posedge clk)
    two_state.l === 0 && !$isunknown(two_state.l));
  i_uninitialized: assert property (@(posedge clk) uninitialized() == 0);

  // reading the member does not remove the x
  i_member: assert property (@(posedge clk) whole.l !== 2'bxx);
  i_bits: assert property (@(posedge clk) whole[1:0] !== 2'bxx);
  i_nested: assert property (@(posedge clk) nested[1].l !== 2'bxx);
  i_isunknown: assert property (@(posedge clk) !$isunknown(whole.l));
  i_two_state: assert property (@(posedge clk) whole.l !== 2'd1);
  i_countbits: assert property (@(posedge clk) $countbits(whole.l, 'x) == 0);
endmodule
