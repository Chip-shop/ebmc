#!/bin/sh
# The resident worker's JSON-lines face against fixed responses: the
# lifecycle, bad requests, the isolation of checks in both orders, the
# 2-bit-counter depth control, reset and assumption (inject) keys, inject
# under --undriven const as on the edited source, k-induction, and poisoning
# after running out of memory in a check, in the open, while reading or
# while serializing. The short open options -I, -D, -l and -y arrive as on
# the command line. These run on the default live encoding; requests-off
# repeats the first group in the debugging mode. The live encoding: parity
# with the command line for MiniSAT and Yices, a Yices encoding above 64 KiB,
# timeouts and recovery (also in certification), invalid deadlines, a live
# solver that rejects the end of a query, and the descriptors of the solvers.
# Needs yices-smt2 on PATH.
# usage: run.sh EBMC
ebmc=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
cd "$(dirname "$0")"
normalize() { sed 's/"ebmc_version": *"[^"]*"/"ebmc_version": "*"/'; }
for t in requests requests-depth requests-reset; do
  "$ebmc" --resident-worker < $t.jsonl | normalize > $t.out
done
# the debugging mode: the same responses, but deadline_ms is refused
"$ebmc" --resident-worker --resident-encoding off < requests.jsonl |
  normalize > requests-off.out
# live MiniSAT and Yices give the command line's verdicts, at two depths and
# again; a Yices encoding (wide.sv, bound 2) of about 370 KB is far above
# the 64 KiB of a pipe
"$ebmc" --resident-worker < requests-live.jsonl | normalize > requests-live.out
"$ebmc" --resident-worker < requests-wide.jsonl | normalize > requests-wide.out
for b in 3 4; do
  for s in "" --yices; do "$ebmc" parity.sv --bound $b $s | grep '^\['; done
done > live-cli.out
"$ebmc" wide.sv --bound 2 --yices | grep '^\[' >> live-cli.out
# a deadline discards the live context, and the next check rebuilds it:
# Yices is killed, MiniSAT stops at its time limit (in whole seconds)
"$ebmc" --resident-worker < requests-timeout.jsonl |
  normalize > requests-timeout.out
# the deadline bounds certification too: here its solver never answers.
# A log that is also a result path, or a VCD file of its --vcd prefix (also
# 'sub/..', whose files are sub/...<property>...), is refused (the
# sentinels there stay as they are). A timeout publishes nothing
# (no requested output file exists) and discards the live context: the next
# check starts a new primary solver (launch 3) before its certification
# (launch 4).
rm -f stall-count cert-2.json cert-2.* cert-3.json
mkdir -p sub
for f in demo.parity.p_two_counterexample.vcd sub/...parity.p_two_counterexample.vcd
do printf 'sentinel\n' > $f; done
( STALL_COUNT=$PWD/stall-count STALL_EXEC=$(command -v yices-smt2) \
  PATH=$PWD/stall-solver:$PATH "$ebmc" --resident-worker < requests-cert.jsonl
  for f in cert-2.json cert-3.json; do
    if [ -e $f ]; then echo "$f exists"; else echo "$f does not exist"; fi
  done
  echo "files cert-2.*: $(ls cert-2.* 2>/dev/null | wc -l)"
  echo "solver launches: $(cat stall-count)"
  for s in demo:demo.parity.p_two_counterexample.vcd \
    sub:sub/...parity.p_two_counterexample.vcd; do
    if printf 'sentinel\n' | cmp -s - ${s#*:}; then
      echo "${s%%:*} sentinel unchanged"
    else echo "${s%%:*} sentinel changed"; fi
  done ) | normalize > requests-cert.out
# a live solver that rejects the end of a query fails the request
PATH=$PWD/pop-solver:$PATH "$ebmc" --resident-worker < requests-pop.jsonl |
  normalize > requests-pop.out
# only descriptors 0, 1 and 2 reach the live solver, also when the worker
# inherits another one, and a one-shot solver reads /dev/null: the probe
# records them at exec, then runs Yices
mkdir -p probe
${CC:-cc} -o probe/yices-smt2 fd-probe.c
rm -f fd-probe.log
( FD_PROBE_LOG=$PWD/fd-probe.log FD_PROBE_EXEC=$(command -v yices-smt2) \
  PATH=$PWD/probe:$PATH "$ebmc" --resident-worker < requests-fd.jsonl 9< /dev/null
  cat fd-probe.log ) | normalize > requests-fd.out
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
for t in requests requests-off requests-depth requests-reset requests-undriven \
  undriven-appended p-minus-1 requests-options options-cli requests-live \
  requests-wide live-cli requests-timeout requests-cert requests-pop \
  requests-fd requests-oom \
  requests-oom-open requests-oom-read serializer-oom; do
  if diff -u $t.expected $t.out; then echo "PASS $t"; else echo "FAIL $t"; status=1; fi
done
exit $status
