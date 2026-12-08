"""Numerical: codex Claim 1 oscillation bound on h_C - h_S for chains E, E' (see chainE_certificate.py),
in directions of the open cone 0 < lam1 < lam2 < lam3 < lam4.  Same LP as osc_gap_lp.py
(BSC-profile dictionary, 401-point grid; grid optima, so the continuum value may be slightly larger).
Also prints a lower bound on h_S (grid nested-envelope formula) for scale."""
import numpy as np
from scipy.optimize import linprog
h = lambda x: np.where((x <= 0) | (x >= 1), 0.0, -x*np.log2(np.clip(x, 1e-300, 1)) - (1-x)*np.log2(np.clip(1-x, 1e-300, 1)))
P = np.linspace(0, 1, 401)
g = lambda d: h(P*(1-d) + (1-P)*d) - h(np.array(d))
ds = np.concatenate([[0], np.geomspace(1e-4, 0.5, 120)])
Dict = np.stack([g(d) for d in ds], axis=1)
def minosc(f):
    n, k = Dict.shape
    c = np.r_[np.zeros(k), 1, 1]
    A = np.block([[-Dict, -np.ones((n, 1)), np.zeros((n, 1))], [Dict, np.zeros((n, 1)), -np.ones((n, 1))]])
    r = linprog(c, A_ub=A, b_ub=np.r_[-f, f], bounds=[(0, None)]*(k+2), method="highs")
    return r.fun
def cav(f):  # upper concave envelope on the grid P
    hull = []
    for i in range(len(P)):
        while len(hull) >= 2:
            i0, i1 = hull[-2], hull[-1]
            if (f[i1]-f[i0])*(P[i]-P[i0]) <= (f[i]-f[i0])*(P[i1]-P[i0]): hull.pop()
            else: break
        hull.append(i)
    return np.interp(P, P[hull], f[hull])
for name, (e, r, p3, p4) in [("E ", (7/20, 1/3, 1/10, 21/200)), ("E'", (16/25, 12/25, 1/5, 119/500))]:
    J = [(1-e)*h(P) + e*g(r), (1-e)*h(P), g(p3), g(p4)]
    print(f"chain {name}: EBSC({e},{r:.4f}), BEC({e}), BSC({p3}), BSC({p4}); capacities", np.round([j.max() for j in J], 4))
    for lam in [(1, 1.02, 1.1, 1.2), (1, 1.05, 1.5, 2), (1, 1.1, 1.3, 1.6), (1, 1.2, 2, 3), (1, 1.5, 2, 2.5), (1, 2, 3, 4)]:
        top = minosc(lam[0]*J[0] - lam[1]*J[1]); bot = minosc(lam[3]*J[3] - lam[2]*J[2])
        g1 = cav(lam[0]*J[0] - lam[1]*J[1]); g2 = cav(g1 + lam[1]*J[1] - lam[2]*J[2])
        g3 = cav(g2 + lam[2]*J[2] - lam[3]*J[3]); hS = (g3 + lam[3]*J[3]).max()
        c4b = 2*lam[1]*e*(1 - float(h(np.array(r))))   # codex Claim 4 with q = 1: osc(J2 - J1) = e (1 - h(r))
        print(f"  lambda={lam}: h_S ~ {hS:.5f}; top osc {top:.5f}, bottom osc {bot:.5f}, Claim-4 top {c4b:.5f}; gap <= {min(top, bot, c4b):.5f}")
