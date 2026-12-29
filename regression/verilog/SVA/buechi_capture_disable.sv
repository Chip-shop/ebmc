module main(input bit clk, rst, rst_n, v_in, d_in);
  bit q, q2, reset;
  always_ff @(posedge clk) begin
    q <= rst ? 0 : d_in;
    q2 <= !rst_n ? 0 : q;
    reset <= rst;
  end

  property pipe;
    bit cap;
    disable iff (rst) (v_in, cap = d_in) |=> q == cap;
  endproperty
  property wrong;
    bit cap;
    disable iff (rst) (v_in, cap = d_in) |=> q != cap;
  endproperty
  property delayed;
    bit cap;
    disable iff (!rst_n) (v_in && !rst, cap = d_in) ##2 1 |-> q2 == cap;
  endproperty
  // The post-edge reset equals rst, even when the old register was clear.
  property settled;
    bit cap;
    disable iff (reset) (v_in, cap = d_in) |=> q == cap;
  endproperty
  p: assert property (@(posedge clk) pipe);
  w: assert property (@(posedge clk) wrong);
  d: assert property (@(posedge clk) delayed);
  s: assert property (@(posedge clk) settled);
endmodule
