"""Random search for a second demand d2 such that the two-demand symmetry-reduced Shannon LP
(../man-corner-lp/caching_lp.py) reaches the MAN rate at M = tN/K.

Usage: python3 search_pairs.py N K t d1 nsamples seed [min_distinct]
"""
import os, sys, random, time
from fractions import Fraction as Fr
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "man-corner-lp"))
from caching_lp import CachingLP
N, K, t = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
d1 = tuple(int(c) - 1 for c in sys.argv[4])
ns, seed = int(sys.argv[5]), int(sys.argv[6])
mind = int(sys.argv[7]) if len(sys.argv) > 7 else 3
man = Fr(K - t, t + 1)
M = Fr(t * N, K)
rng = random.Random(seed)
seen = set()
best = (0, None)
while len(seen) < ns:
    d2 = tuple(rng.randrange(N) for _ in range(K))
    if len(set(d2)) < mind or d2 == d1 or d2 in seen:
        continue
    seen.add(d2)
    t0 = time.time()
    L = CachingLP(N, K, [d1, d2])
    r, _ = L.solve(float(M))
    s2 = "".join(str(c + 1) for c in d2)
    flag = "  <== MAN" if r is not None and r > float(man) - 1e-7 else ""
    print(f"({N},{K},{t}) D={sys.argv[4]};{s2} LP={r:.6f} MAN={float(man):.6f} [{time.time()-t0:.0f}s]{flag}", flush=True)
    if r > best[0]:
        best = (r, s2)
print("best", best)
