#!/bin/sh
# The resident worker's JSON-lines face against fixed responses: the
# lifecycle, bad requests, the isolation of checks in both orders, the
# 2-bit-counter depth control, reset and assumption (inject) keys, inject
# under --undriven const as on the edited source, k-induction, and poisoning
# after running out of memory in a check, in the open, while reading or
# while serializing. The short open options -I, -D, -l and -y arrive as on
# the command line.
# usage: run.sh EBMC
ebmc=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
cd "$(dirname "$0")"
normalize() { sed 's/"ebmc_version": *"[^"]*"/"ebmc_version": "*"/'; }
for t in requests requests-depth requests-reset; do
  "$ebmc" --resident-worker < $t.jsonl | normalize > $t.out
done
# -I, -D, -l and -y: options.sv proves only if all four arrive
"$ebmc" --resident-worker < requests-options.jsonl |
  normalize > requests-options.out
"$ebmc" -I include -D EVEN -l lib/one.v -y ydir options.sv --bound 3 |
  grep '^\[' > options-cli.out
"$ebmc" --resident-worker < requests-undriven.jsonl | normalize > requests-undriven.out
# the command line on the source with the item appended gives the same verdicts
"$ebmc" undriven-appended.sv --undriven const --bound 3 | grep '^\[' > undriven-appended.out
# an attached -p value that starts with a dash, as on the command line
"$ebmc" iso.sv --bound 3 -p-1 | grep '^\[' > p-minus-1.out
# a check that runs out of memory poisons the worker
( ulimit -v 400000; "$ebmc" --resident-worker < requests-oom.jsonl ) | normalize > requests-oom.out
# so does running out of memory during the open
awk 'BEGIN { print "module big(input clk);";
  for(i = 0; i < 200000; i++) print "  wire [31:0] w" i " = " i ";";
  print "endmodule" }' > big.sv
( ulimit -v 400000; "$ebmc" --resident-worker < requests-oom-open.jsonl ) | normalize > requests-oom-open.out
# so does running out of memory while reading a request: the worker answers
# and exits with code 6
( ulimit -v 100000; head -c 300000000 /dev/zero | tr '\0' a |
  "$ebmc" --resident-worker; echo "exit=$?" ) > requests-oom-read.out 2>/dev/null
# and so does an allocation failure while serializing a response: the
# preloaded operator new fails the string buffer's growth to 513 bytes once
${CXX:-c++} -shared -fPIC -o serializer-oom.so serializer-oom.cpp -ldl
( LD_PRELOAD=./serializer-oom.so "$ebmc" --resident-worker \
    < serializer-oom.jsonl 2> serializer-oom.err; echo "exit=$?";
  cat serializer-oom.err ) > serializer-oom.out
status=0
for t in requests requests-depth requests-reset requests-undriven \
  undriven-appended p-minus-1 requests-options options-cli requests-oom \
  requests-oom-open requests-oom-read serializer-oom; do
  if diff -u $t.expected $t.out; then echo "PASS $t"; else echo "FAIL $t"; status=1; fi
done
exit $status
