"""Continuation scan in p of Q1(D_p (x) E_{1/2,d}); saves best inputs to erasure_inputs/.
Usage: python erasure_side_scan.py d p_start p_stop step [restarts]"""
import sys, os
import numpy as np
from erasure_side_opt import optimize, dep_kraus
d = int(sys.argv[1]); p0, p1, st = map(float, sys.argv[2:5])
rs = int(sys.argv[5]) if len(sys.argv) > 5 else 4
SAVE = False  # set True to keep the inputs in erasure_inputs/
prev = []
for p in np.arange(p0, p1 + 1e-12, st):
    v, rho = optimize(dep_kraus(p), d, restarts=rs, seed=int(p * 1e5), starts=prev)
    prev = [rho]
    print(f"d={d} p={p:.4f} Q1>={v:.4e} eigs={np.round(np.linalg.eigvalsh(rho)[::-1],3)}", flush=True)
    if SAVE: os.makedirs(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'erasure_inputs'), exist_ok=True); np.save(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'erasure_inputs', f'rho_d{d}_p{p:.4f}.npy'), rho)
