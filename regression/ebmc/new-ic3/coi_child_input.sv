// A child input port is bound by `c.in == cnt'. With --coi-seed and outside
// the cone of a property, the binding is a definition that the cone of
// influence omits, so the driver cnt is not retained either.
module child(input logic clk, input logic [7:0] in, output logic [7:0] out);
  always_ff @(posedge clk) out <= in;
endmodule

module main(input logic clk, input logic y);
  logic [7:0] cnt = 0;
  always_ff @(posedge clk) cnt <= cnt + 1;
  logic [7:0] o;
  child c(.clk(clk), .in(cnt), .out(o));
  logic q = 0;
  always_ff @(posedge clk) q <= y;
  safe: assert property (@(posedge clk) q == $past(y));
  late: assert property (@(posedge clk) o != 8'd3);
endmodule
