#!/usr/bin/env bash
# each run on its own PHYSICAL core, its hyperthread sibling left idle (cpu pairs 0/1, 2/3, 6/7)
D=/tmp/claude-1000/-home-charlielidbury-repos-ochre/47a23db5-c2b3-4bf2-bc24-1e87718330b3/scratchpad/arch1
cd /home/charlielidbury/repos/ochre-arch1/ochr/core/lean || exit 1
B=.lake/build/bin/certdump
taskset -c 2 $B 4 > $D/lvl4.txt 2>&1 & p4=$!
taskset -c 6 $B 3 > $D/lvl3.txt 2>&1 & p3=$!
( for l in 0 1 2; do taskset -c 0 $B $l > $D/lvl$l.txt 2>&1; echo "lvl$l exit $?"; done ) & ps=$!
wait $ps; echo "seq done"
wait $p3; echo "lvl3 exit $?"
wait $p4; echo "lvl4 exit $?"
echo MEASUREDONE
