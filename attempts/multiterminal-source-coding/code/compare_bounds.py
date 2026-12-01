"""Symmetric sum-rate at D1=D2=D: BT (numerical inner, exact formulas) vs certified outer bounds.
Usage: python compare_bounds.py p   (BT points produced by bt_lagrangian.py, saved to btpts_<p>.npy)"""
import sys, numpy as np
from bt_posterior_lib import *
p = float(sys.argv[1]); rho = 1 - 2 * p
def lower_hull(pts):
    pts = sorted(set(pts)); H = []
    for P in pts:
        while len(H) >= 2 and (H[-1][0]-H[-2][0])*(P[1]-H[-2][1]) - (H[-1][1]-H[-2][1])*(P[0]-H[-2][0]) <= 0: H.pop()
        H.append(P)
    return H
pts = [(0.5, 0.0), (0.0, 1 + h(p))]
try:
    for row in np.load(f'btpts_{p}.npy'): pts.append((row[1], row[2]))
except FileNotFoundError: pass
for q in np.linspace(0, 0.5, 2001):   # analytic families: symmetric BSC, single-encoder (mirror TS)
    pts.append((q, 1 + h(star(p, star(q, q))) - 2 * h(q)))
    pts.append(((q + star(p, q)) / 2, 1 - h(q)))
H = lower_hull(pts); hx = [t[0] for t in H]; hy = [t[1] for t in H]
print(f"p={p}  D | BT-hull(num) | MGL-Fano(new,cert) | SDPI-lin | central LB | max outer | gap")
for D in [0.01, 0.02, 0.03, 0.05, 0.08, 0.1, 0.125, 0.15, 0.2, 0.25, 0.3, 0.4, 0.45]:
    bt = np.interp(D, hx, hy); mg = mgl_fano_sum(p, D); sl = sdpi_linear_sum(p, D); ce = centralized_lower(p, D)
    ob = max(mg, sl, ce)
    print(f"{D:6.3f} {bt:9.5f} {mg:9.5f} {sl:9.5f} {ce:9.5f} {ob:9.5f} {bt-ob:8.5f}")
