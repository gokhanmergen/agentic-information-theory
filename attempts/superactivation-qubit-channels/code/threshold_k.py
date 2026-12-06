"""Positivity threshold of Q1(N (x) A_{1/2}^{(x)k}) by continuation in p (fast analytic-
gradient optimiser), for N = D_p (depolarizing) or the two-Pauli channel T_p.
Saves the last positive input to OUTDIR.  Usage: python3 threshold_k.py dep|twopauli k p0 step OUTDIR [init.npy]"""
import sys
import numpy as np
from fastopt import maximise
from product_coherent_info import dep, ampdamp, pauli, tensor_kraus

fam, k, p, step, out = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4]), sys.argv[5]
chan = (lambda q: dep(q)) if fam == "dep" else (lambda q: pauli(q / 2, 0.0, q / 2))
d = 2 ** (k + 1)
rng = np.random.default_rng(0)
prev = np.load(sys.argv[6]) if len(sys.argv) > 6 else None
last_pos = None
while True:
    K = chan(p)
    for _ in range(k):
        K = tensor_kraus(K, ampdamp(0.5))
    starts = ([prev] if prev is not None else []) + [rng.normal(size=2 * d * d) for _ in range(6 if prev is None else 0)]
    val, rho = maximise(K, d, starts)
    print(f"{fam} k={k} p={p:.5f}: Q1 >= {val:+.4e}", flush=True)
    if val <= 1e-9:
        break
    prev, last_pos = rho, (p, val)
    np.save(f"{out}/rho_{fam}_k{k}_p{p:.5f}.npy", rho)
    p += step
print(f"{fam} k={k}: last positive p = {last_pos[0]:.5f} (Q1 >= {last_pos[1]:.3e})")
