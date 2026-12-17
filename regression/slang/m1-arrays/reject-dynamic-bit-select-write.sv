module main(
  input bit clk,
  input bit [1:0] idx,
  input bit d,
  output logic [3:0] q
);
  always_ff @(posedge clk)
    q[idx] <= d;
endmodule
