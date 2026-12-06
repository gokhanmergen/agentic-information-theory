import sys, pickle, time
import numpy as np
from fractions import Fraction
from symslice import *
b = sys.argv[1]
D = pickle.load(open(f"loop_{b}.pkl", "rb"))
sl = Slice(D["sizes"])
aw = D.setdefault("asym_wit", {})
left = []
t0 = time.time()
for r in D["left"]:
    w = asym_coverage_witness(sl, r)
    if w:
        k, d, n = w
        # exact re-check
        h = np.zeros(64)
        for S in MASKS:
            h[S] = min(d, sum(c for U, c in n.items() if U & S))
        L = int(np.lcm.reduce(sl.cnt.astype(int)))
        assert normalise([Fraction(int(round(x * L))) for x in sl.avg(h)]) == r
        aw[r] = w
    else:
        left.append(r)
    print(f"{len(aw)} witnessed, {len(left)} left ({time.time()-t0:.0f}s)", flush=True)
D["left"] = left
pickle.dump(D, open(f"loop_{b}.pkl", "wb"))
for r in left: print("  left", dict(zip(sl.keys, r)))
