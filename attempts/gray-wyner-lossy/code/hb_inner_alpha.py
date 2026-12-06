"""Inner R_HB for the Claim-5 benchmark with penalty continuation (weights 1e2 -> 1e7) and strict
feasibility D1, D2 <= 0.05 + 1e-7.  The best (|U0|,|U1|=|U2|) = (3,3) witness channel is saved to
hb_inner_witness.npy and re-evaluated.  Usage: python3 hb_inner_alpha.py SEED STARTS"""
import sys, numpy as np
import hb_window as m
from scipy.optimize import minimize
rng = np.random.default_rng(int(sys.argv[1])); STARTS = int(sys.argv[2])
def f(z, a, b, w):
    R, d1, d2 = m.inner(z, True, a, b)
    return R + w*(max(0, d1 - m.D + 1e-6)**2 + max(0, d2 - m.D + 1e-6)**2)
for a, b in [(2, 2), (3, 3), (4, 3)]:
    best = (np.inf, None, None)
    for _ in range(STARTS):
        z = rng.normal(scale=rng.choice([1, 3, 8]), size=2*a*b*b)
        for w in [1e2, 1e4, 1e6, 1e7]:
            z = minimize(f, z, args=(a, b, w), method='L-BFGS-B', options={'maxiter': 3000}).x
        R, d1, d2 = m.inner(z, True, a, b)
        if d1 <= m.D + 1e-7 and d2 <= m.D + 1e-7 and R < best[0]: best = (R, (d1, d2), z)
    print(f"|U0|={a} |U1|=|U2|={b}: inner R_HB <= {best[0]:.5f}  attained at D=({best[1][0]:.7f},{best[1][1]:.7f})", flush=True)
    if (a, b) == (3, 3): np.save('hb_inner_witness.npy', m.chan(best[2], (a, b, b)))
