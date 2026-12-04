module main(input bit clk, req);
  first: assume property (@(posedge clk) req);
  following: assume property (@(posedge clk) req |=> !req);
endmodule
