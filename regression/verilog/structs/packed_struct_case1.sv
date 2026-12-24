// A packed structure is treated as a vector (1800-2017 7.2.1), also in case
// statements and items.
module main(input clk, input [2:0] in);

  typedef struct packed { logic [1:0] h; logic l; } st;
  typedef union packed { logic [2:0] v; st s; } un;

  st z;
  un u;
  logic [2:0][0:0] p;
  assign z = in;
  assign u = in;
  assign p = in;

  logic [1:0] y, w, wild, un_y, pa_y;
  always_comb begin
    case(z) 3'd5: y = 1; {1'b0, in[1:0]}: y = 2; default: y = 0; endcase
    case(3'd5) z: w = 1; default: w = 0; endcase
    casez(z) 3'b1??: wild = 1; 5'd3: wild = 2; default: wild = 0; endcase
    case(u) 3'd5: un_y = 1; z: un_y = 2; default: un_y = 0; endcase
    case(p) 3'd5: pa_y = 1; z: pa_y = 2; default: pa_y = 0; endcase
  end

  operand: assert property (@(posedge clk)
    y == (in == 5 ? 1 : in < 4 ? 2 : 0));
  item: assert property (@(posedge clk) w == (in == 5));
  casez_item: assert property (@(posedge clk)
    wild == (in >= 4 ? 1 : in == 3 ? 2 : 0));
  packed_union: assert property (@(posedge clk) un_y == (in == 5 ? 1 : 2));
  packed_array: assert property (@(posedge clk) pa_y == (in == 5 ? 1 : 2));
  property_case: assert property (@(posedge clk)
    case(z) 3'd5: in == 5; default: in != 5; endcase);

endmodule
