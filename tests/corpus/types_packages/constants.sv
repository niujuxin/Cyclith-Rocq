package tiny_constants;
  typedef logic [1:0] word_t;
  localparam word_t MASK = 2'b10;
  function automatic word_t transform(input word_t x);
    return x ^ MASK;
  endfunction
endpackage
