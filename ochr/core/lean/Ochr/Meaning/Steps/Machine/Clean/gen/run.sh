#!/bin/sh
# The machine-clean induction, regenerated and counted (mc4). Run from ochr/core/lean: sh Ochr/Meaning/Steps/Machine/Clean/gen/run.sh
# 1. every step into Clean/Try/ (not root-imported), built by name; 2. the count (Clean/gen/closed.txt);
# 3. the closing steps alone into Clean/Step*.lean (root-imported, green).
set -e
M=Ochr.Meaning.Steps.Machine.Clean
D=Ochr/Meaning/Steps/Machine
LOG=${TMPDIR:-/tmp}/clean_try.log
(cd $D && rm -f Clean/Try/Step*.lean Clean/Step*.lean && python3 Clean/gen/lgen.py && python3 Clean/gen/cgen.py)
T=$(cd $D/Clean/Try && ls Step*.lean | sed "s/\.lean//; s/^/$M.Try./" | tr '\n' ' ')
taskset -c 0-13 lake build $M.IH $T > $LOG 2>&1 || true
python3 $D/Clean/gen/count.py $LOG > $LOG.count; head -2 $LOG.count
(cd $D && python3 Clean/gen/cgen.py --closed)
S=$(cd $D/Clean && ls Step*.lean | sed "s/\.lean//; s/^/$M./" | tr '\n' ' ')
taskset -c 0-13 lake build $S
