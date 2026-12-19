module bus(inout wire [1:0] pad);
endmodule

module main;
  wire [1:0] pad;
  bus u(.*);
endmodule
