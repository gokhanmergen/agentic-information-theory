"""Continuation scan of Q1(D_p (x) AD_g) in p (g fixed), warm-starting each p from the
previous optimal input.  Usage: python3 threshold_scan.py g p_start p_end steps"""
import sys
import numpy as np
from product_coherent_info import dep, ampdamp, tensor_kraus, q1

g, p0, p1, n = float(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4])
prev = []
for p in np.linspace(p0, p1, n):
    val, rho = q1(tensor_kraus(dep(p), ampdamp(g)), 4, restarts=8, seed=11, extra_starts=prev)
    prev = [rho] if rho is not None else []
    q1d = 1 - (-(1 - p) * np.log2(1 - p) - p * np.log2(p)) - p * np.log2(3)
    print(f"g={g} p={p:.5f}: Q1(D_p x AD_g) >= {val:+.4e}   [Q1(D_p) alone = {max(q1d, 0):.3e}]", flush=True)
