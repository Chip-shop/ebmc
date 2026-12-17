// IEEE 1800-2017 6.20.1 makes P local (a parameter port list is present, even
// if empty), so the override below is illegal. EBMC accepts it and applies the
// override; this pins that behavior.
// It pins a known native defect (EBMC checks P == 2, not the source's P == 1), not correct behavior.
module sub #() (input clk);
  parameter P = 1;
  p1: assert property (@(posedge clk) P == 2);
endmodule

module main(input clk);
  sub #(.P(2)) s(.clk(clk));
endmodule
