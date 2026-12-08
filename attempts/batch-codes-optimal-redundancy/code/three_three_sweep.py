"""Sweep: for each prime p and each non-stored slope s of PQ, find a triangle choice (a,b,c) whose
linear system for E is solvable, build the six recoveries and verify them independently."""
import sys, itertools
from three_three_verify import check
from three_three_linear import any_choice
primes = [q for q in range(5, int(sys.argv[1]) + 1) if all(q % d for d in range(2, q))]
for p in primes:
    bad = []
    for s in [None] + list(range(p)):
        ch = any_choice(p, s, 5)
        if ch is None or check(p, s, *ch) is None: bad.append(s)
    print(p, "unserved PQ-directions (None=vertical):", bad, flush=True)
