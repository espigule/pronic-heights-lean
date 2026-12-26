#!/bin/sh
# Replays every module of the project in the Lean kernel with `leanchecker`, which comes with Lean.
# Run from the directory of the Lake project, after `lake build`.
status=0
for f in $(find Pronic Gaps ArithmeticTopology -name '*.lean' | sort); do
  m=$(echo "${f%.lean}" | tr / .)
  if lake env leanchecker "$m" > /dev/null 2>&1; then echo "leanchecker $m: exit 0"
  else echo "leanchecker $m: FAILED"; status=1; fi
done
exit $status
