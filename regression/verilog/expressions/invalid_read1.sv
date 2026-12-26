// A division by zero and a select outside of a four-state vector give x, which
// is an arbitrary value once it is stored, whatever the solver uses for these.
module main(input clk, input logic [3:0] v, input logic [2:0] i,
            input bit [3:0] two_state, a, b, input bit [1:0] j);
  localparam logic [3:0] pattern = 4'b1xz0;
  wire [3:0] quotient = a / b, remainder = a % b;
  wire selected = v[i], part_bit = pattern[i +: 1];
  wire [1:0] part = v[i +: 2], driven;
  assign driven[0] = v[i], driven[1] = 0;
  bit [3:0] converted;
  assign converted = two_state[i];
  // the x of an expression is exact until it is stored
  wire [1:0] merged = v[i] ? 2'b10 : 2'b01;
  wire cancelled = v[i] ^ v[i];
  // a slice of a large memory, and an explicit z behind a runtime index
  logic [7:0] memory [0:99];
  logic [6:0] address;
  wire [7:0] read = memory[address];
  logic [3:0] z;
  logic is_z;
  always_comb begin z = 4'b1zz0; is_z = z[j +: 2] === 2'bzz; end

  r_div: assert property (@(posedge clk) b == 0 |-> quotient == 15);
  r_mod: assert property (@(posedge clk) b == 0 |-> remainder == a);
  r_bit: assert property (@(posedge clk) i == 4 |-> selected == 0);
  r_direct: assert property (@(posedge clk) i == 4 |-> v[i] == 0);
  r_part: assert property (@(posedge clk) i == 3 |-> part[1] == 0);
  r_pattern: assert property (@(posedge clk) i == 4 |-> part_bit == 0);
  r_merged: assert property (@(posedge clk) merged != 2'b00);
  r_cancelled: assert property (@(posedge clk) cancelled == 0);
  r_driven: assert property (@(posedge clk) i == 4 |-> driven == 0);
  r_memory: assert property (@(posedge clk) address == 100 |-> read == 0);

  p_div: assert property (@(posedge clk) b == 2 |-> quotient == a >> 1);
  p_bit: assert property (@(posedge clk) i == 3 |-> selected == v[3]);
  p_part: assert property (@(posedge clk) i == 3 |-> part[0] == v[3]);
  p_pattern: assert property (@(posedge clk) i == 3 |-> part_bit == 1);
  p_two_state: assert property (@(posedge clk) i >= 4 |-> converted == 0);
  p_memory: assert property (@(posedge clk) address == 7 |-> read == memory[7]);
  p_z: assert property (@(posedge clk) j == 1 |-> is_z);
endmodule
