"""Sweep of the (grid, non-rigorous) HB dual lower bound over D1 = D2 = D for the
BEC(0.45)/BSC(0.11) benchmark, versus max(WZ1, WZ2).  Uses hb_dual_envelope.py (N=4001).
Usage: python3 hb_dual_sweep.py > hb_dual_sweep.log"""
import numpy as np
from scipy.optimize import minimize
import hb_dual_envelope as H

x0 = np.array([0.0, 0.93, 2.65])
for D in [0.01, 0.02, 0.03, 0.04, 0.05, 0.06, 0.07, 0.08, 0.09, 0.10]:
    H.D1 = H.D2 = D
    best = None
    for start in (x0, np.array([0.5, 1.0, 2.0]), np.array([0.0, 2.0, 5.0])):
        res = minimize(lambda t: -H.dual(t), start, method="Nelder-Mead",
                       options={"xatol": 1e-6, "fatol": 1e-9, "maxiter": 1500})
        if best is None or res.fun < best.fun:
            best = res
    x0 = best.x
    wz1 = H.E * (1 - float(H.h(np.array(min(D / H.E, 0.5)))))
    wz2 = H.wz_bsc(D)
    lb = -best.fun
    print(f"D={D:.2f}  dual LB={lb:.5f}  WZ1={wz1:.5f}  WZ2={wz2:.5f}  gap={lb-max(wz1,wz2):+.5f}"
          f"  lam*={min(max(best.x[0],0),1):.3f} mu*=({best.x[1]:.3f},{best.x[2]:.3f})", flush=True)
