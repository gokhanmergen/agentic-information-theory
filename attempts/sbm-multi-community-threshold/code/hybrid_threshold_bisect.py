"""Empirical subadditivity threshold c*(q) for S_q-symmetric pairs (same families as hybrid_subadditivity_check.py):
bisection on c over a fixed sample of 4000 random symmetric pairs plus a grid of Potts pairs (lambda1, lambda2) on
[-1/(q-1), 1]^2 (41 x 41).  Reports c*(q)/c_an(q).  An upper estimate of the true threshold on these families."""
import numpy as np
from hybrid_subadditivity_check import c_an, Ifc, joint, potts, sym_channel
for q in (3, 4, 5):
    pairs = [(sym_channel(q), sym_channel(q)) for _ in range(4000)]
    lams = np.linspace(-1/(q-1), 1, 41)
    pairs += [(potts(q, a), potts(q, b)) for a in lams for b in lams]
    J = [joint(A, B) for A, B in pairs]
    ok = lambda c: min(Ifc(A, c) + Ifc(B, c) - Ifc(Jab, c) for (A, B), Jab in zip(pairs, J)) >= -1e-12
    lo, hi = c_an(q), 10*c_an(q)
    for _ in range(30):
        mid = (lo + hi)/2
        if ok(mid): lo = mid
        else: hi = mid
    print(f"q={q}: c_an={c_an(q):.5f}, empirical threshold c* ~ {lo:.5f} = {lo/c_an(q):.3f} c_an", flush=True)
