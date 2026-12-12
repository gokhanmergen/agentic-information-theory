"""Continuation in p for the SSW Lemma-1 integrand f/2 of D_p (see qss_lemma1_opt.py).

Starts at p0 with 6 random restarts, then steps p upward, warm-starting from the previous
optimum (plus 2 perturbed restarts).  Saves the best factor M (rho = M M^dag / tr) at each
p whose value is > 1e-9 to certified_inputs/qss_M_dA{dA}_dF{dF}_p{p}.npy.  Float64, local.

Usage: python3 qss_continuation.py dA dF r p0 step nsteps [warm_start_M.npy]
(a warm-start M with fewer than r columns is padded with small random columns)
"""
import os
import sys
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from qss_lemma1_opt import run  # noqa: E402

dA, dF, r = map(int, sys.argv[1:4])
p0, step, nsteps = float(sys.argv[4]), float(sys.argv[5]), int(sys.argv[6])
n = dA * 2 * dF
out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certified_inputs")
x = None
rng = np.random.default_rng(7)
if len(sys.argv) > 7:
    M0 = np.load(sys.argv[7])
    if M0.shape[1] < r:
        M0 = np.hstack([M0, 1e-3 * rng.normal(size=(n, r - M0.shape[1]))])
    x = np.concatenate([M0.real.ravel(), M0.imag.ravel()])
for k in range(nsteps):
    p = round(p0 + k * step, 6)
    cands = []
    if x is None:
        for s in range(6):
            cands.append(run(p, dA, dF, r, s, iters=5000))
    else:
        cands.append(run(p, dA, dF, r, 0, x0=x, iters=5000))
        for s in range(2):
            cands.append(run(p, dA, dF, r, 0, x0=x + 0.05 * rng.normal(size=x.size), iters=5000))
    v, x = max(cands, key=lambda t: t[0])
    print(f"p={p:.5f} max f/2 = {v / 2:.4e}", flush=True)
    if v > 2e-9:
        M = (x[:n * r] + 1j * x[n * r:]).reshape(n, r)
        np.save(os.path.join(out, f"qss_M_dA{dA}_dF{dF}_p{p:.5f}.npy"), M)
