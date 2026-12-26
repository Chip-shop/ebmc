// The arguments that system tasks write get an arbitrary value.
module main(input clk);
  int scanned = 2, plus = 3;
  bit [7:0] mem [2] = '{4, 5}, untouched = 6;

  initial begin
    $sscanf("7", "%d", scanned);
    if(!$value$plusargs("P=%d", plus)) plus = 8;
    $readmemh("file.hex", mem);
  end

  r_sscanf: assert property (@(posedge clk) scanned == 2);
  r_plusargs: assert property (@(posedge clk) plus == 8);
  r_readmem: assert property (@(posedge clk) mem[1] == 5);
  p_untouched: assert property (@(posedge clk) untouched == 6);
endmodule
