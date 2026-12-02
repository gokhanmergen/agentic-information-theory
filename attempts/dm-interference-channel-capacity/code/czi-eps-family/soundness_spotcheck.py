"""Soundness spot-check for certify_hk1_binary_czi.py (a necessary condition, not a proof):
for random p-intervals P, the certified box bound UB(P) must dominate the float value of
g + Cf (grid envelope, 4001 q-points) at sample points p in P.  Prints the minimum slack
UB(P) - max_{samples} float value over all tested boxes (must be >= 0 up to ~1e-9 grid error).
Usage: python soundness_spotcheck.py AL BE GA DE LAM NBOX SEED
"""
import sys
import numpy as np
from mpmath import iv
al, be, ga, de, lam, nbox, seed = sys.argv[1:8]
sys.argv = ["x", al, be, ga, de, lam, "1"]
import certify_hk1_binary_czi as C
rng = np.random.default_rng(int(seed))
worst = None
for t in range(int(nbox)):
    w = 2.0 ** -rng.integers(6, 13)
    c = rng.uniform(w / 2, 1 - w / 2)
    P = iv.mpf([c - w / 2, c + w / 2])
    ub, _ = C.box_bound(P, max(iv.mpf("1e-5"), 2 * (P.b - P.a)))
    vals = []
    for p in np.linspace(float(P.a), float(P.b), 5)[1:-1]:
        g, f = C.gf_float(p, C.GQ)
        vals.append((g + C.envelope(f)).max())
    slack = float(ub.b) - max(vals)
    worst = slack if worst is None or slack < worst else worst
print(f"tested {nbox} random p-boxes: min slack UB - float value = {worst:.3e}  ({'OK' if worst > -1e-9 else 'VIOLATION'})")
