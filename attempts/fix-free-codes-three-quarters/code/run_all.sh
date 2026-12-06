#!/bin/sh
# Heuristic verifier for L = 4..9, then the exact solver on every profile the heuristic left unresolved.
S=${S:-/private/tmp/claude-501/s/200396613427/scratchpad}
clang -O3 -o $S/ffv ff_verify_independent.c && clang -O3 -o $S/ffx ff_exact.c || exit 1
for L in 4 5 6 7 8 9; do $S/ffv $L; done > ff_verify_independent.log
cat ff_verify_independent.log
grep "UNRESOLVED profile:" ff_verify_independent.log | sed 's/.*UNRESOLVED profile://' | while read p; do $S/ffx $p; done > ff_exact_unresolved.log
cat ff_exact_unresolved.log
echo "exact solver: $(grep -c 'found and re-checked' ff_exact_unresolved.log) solved, $(grep -c NONE ff_exact_unresolved.log) impossible"
