module main(input bit clk, rst, req, gnt);
  invariant_req: assume property (@(posedge clk) req);
  following_grant: assume property (@(posedge clk) rst |=> gnt);
  grant_history: assume property (@(posedge clk) gnt == $past(rst));
  selected: assert property (@(posedge clk) req);
  disabled: assert property (@(posedge clk) !req);
`ifdef UNBOUNDED
  eventually_ready: assume property (@(posedge clk) s_eventually !rst);
`endif
endmodule
