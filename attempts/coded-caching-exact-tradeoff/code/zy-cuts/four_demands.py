"""Shannon LP for (5,5,M=1) with the best 3-demand list plus one extra demand (random sample)."""
import sys, time, itertools
import numpy as np
sys.path.insert(0, "../man-corner-lp")
from caching_lp import CachingLP
base = ["11234", "53211", "31142"]
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
cands = set()
while len(cands) < int(sys.argv[2]) if len(sys.argv) > 2 else 20:
    d = "".join(str(x) for x in rng.integers(1, 6, size=5))
    if d not in base: cands.add(d)
best = (0, None)
for d in sorted(cands):
    t = time.time()
    lp = CachingLP(5, 5, [tuple(int(c) - 1 for c in s) for s in base + [d]])
    R, _ = lp.solve(1.0)
    print(f"{R:.6f}  {base + [d]}  ({time.time()-t:.0f}s, classes {lp.m})", flush=True)
    if R and R > best[0]: best = (R, d)
print("BEST", best)
