"""Same as three_three_sweep.py but over primes lo <= p <= hi.  Usage: python three_three_sweep_range.py lo hi"""
import sys
from three_three_verify import check
from three_three_linear import any_choice

lo, hi = int(sys.argv[1]), int(sys.argv[2])
for p in [q for q in range(max(lo, 5), hi + 1) if all(q % d for d in range(2, q))]:
    bad = []
    for s in [None] + list(range(p)):
        ch = any_choice(p, s, 5)
        if ch is None or check(p, s, *ch) is None:
            bad.append(s)
    print(p, "unserved PQ-directions (None=vertical):", bad, flush=True)
