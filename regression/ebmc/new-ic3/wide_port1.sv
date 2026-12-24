// first is a copy of a 32-bit word that reaches the child through a port.
module child(input logic clk, rst, valid, stall, input logic [31:0] data);
  logic busy;
  logic [31:0] first;

  always_ff @(posedge clk) begin
    busy <= !rst && valid && stall;
    if(!busy) first <= data;
  end

  p: assert property (@(posedge clk) disable iff (rst)
    busy |-> data == first);
endmodule

module main(input logic clk, rst, push, stall, input logic [31:0] word);
  logic valid;
  logic [31:0] data;

  always_ff @(posedge clk)
    if(rst) valid <= 0;
    else if(!valid || !stall) begin
      valid <= push;
      data <= word;
    end

  child c(.*);
endmodule
