#!/bin/sh
# Exhaustive check of the binary 3/4 fix-free conjecture at maximum length L = 10 and L = 11.
# Stage 1: shared-prefix greedy DFS (ff_L11_fast.c) over all exact-3/4 profiles, P parallel processes.
# Stage 2: every profile the greedy leaves unresolved goes to the complete backtracking solver (ff_exact_L12.c),
#          first with increasing-value branching, then with greedy-score branching for any that hit the node limit.
# Stage 3: profiles still unresolved go to randomized greedy restarts (witness search only; every witness re-checked).
# Usage: sh run_L10_L11.sh [L] [P] [workdir]
L=${1:-10}; P=${2:-8}; S=${3:-${TMPDIR:-/tmp}/ff_run}
D=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$S" && cd "$S" || exit 1
clang -O3 -march=native -o fff "$D/ff_L11_fast.c" && clang -O3 -march=native -o ffx "$D/ff_exact_L12.c" || exit 1
i=0; while [ $i -lt $P ]; do ./fff $L $P $i 1 8 > g${L}_$i.txt & i=$((i+1)); done; wait
grep -h SUMMARY g${L}_*.txt | awk '{split($5,a,"=");split($6,b,"=");split($7,c,"=");p+=a[2];v+=b[2];f+=c[2]} END {print "L='$L' profiles", p, "greedy-verified", v, "greedy-failed", f}'
cat g${L}_*.txt | grep '^FAIL' > fail${L}.txt
split -l $(( ($(wc -l < fail${L}.txt) + P - 1) / P + 1 )) fail${L}.txt fp${L}_
for f in fp${L}_*; do ./ffx 200000 0 < $f > ex${L}_$f.txt & done; wait
cat ex${L}_fp${L}_*.txt | grep -E 'LIMIT' | sed 's/^profile //; s/:.*//' > lim${L}.txt
./ffx 5000000 1 < lim${L}.txt > ex${L}_score.txt
cat ex${L}_score.txt | grep -E ': LIMIT' | sed 's/^profile //; s/:.*//' > lim${L}b.txt
./ffx 3000 2 < lim${L}b.txt > ex${L}_random.txt
echo "exact stage (value order): $(cat ex${L}_fp${L}_*.txt | grep -c FOUND) found, $(cat ex${L}_fp${L}_*.txt | grep -c NONE) impossible, $(wc -l < lim${L}.txt) hit limit"
echo "exact stage (score order on the rest): $(grep -c FOUND ex${L}_score.txt) found, $(grep -c NONE ex${L}_score.txt) impossible, $(grep -c ': LIMIT' ex${L}_score.txt) hit limit"
echo "randomized-restart stage on the rest: $(grep -c FOUND ex${L}_random.txt) found, $(grep -c ': LIMIT' ex${L}_random.txt) unresolved"
