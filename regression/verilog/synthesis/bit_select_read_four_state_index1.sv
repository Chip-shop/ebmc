// a four-state index keeps its numeric type when it reads a vector bit
module main(input choose_x, input [7:0] data);
  p: assert final (!choose_x -> data[choose_x ? 2'b0x : 2'b00] == data[0]);
endmodule
