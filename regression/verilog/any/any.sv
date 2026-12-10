module any_free(input logic clk);
`ifdef CONST_WIRE
    (* anyconst *) wire [3:0] x;
`elsif CONST_REG
    (* anyconst *) reg [3:0] x;
`elsif SEQ_WIRE
    (* anyseq *) wire [3:0] x;
`else
    (* anyseq *) reg [3:0] x;
`endif
    reg init = 1'b1;
    reg [3:0] first = 4'd0;
    always @(posedge clk) begin
        init <= 1'b0;
        if (init) first <= x;
    end
    // Yosys: proved for anyconst (x never changes), refuted for anyseq.
    p_stable: assert property (@(posedge clk) !init |-> x == first);
    // Yosys: refuted for both (the initial value is free).
    p_free: assert property (@(posedge clk) x != 4'd5);
endmodule
