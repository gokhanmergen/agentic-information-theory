"""Sanity numerics for Theorem 1 (class D: every x1-section of the X2 -> Y1 channel is either an
injective deterministic map or independent of x2).  Two members:
  AND  : Y1 = X1 * X2 over {0,1}          (eps = 1 member of the W_eps family)
  MUL3 : Y1 = X1 * X2 mod 3 over {0,1,2}
Theorem 1 proves max_C(lam R1 + R2) = V_1 (single-letter TIN) for all lam >= 0; here we check that
the k-letter TIN optimiser (k = 2, 3 for AND; k = 2 for MUL3) finds nothing above V_1.
Purely a consistency check (float optimisation, fixed seeds); not part of any proof.
Needs numpy + scipy.  Usage: python class_D_numerics.py
"""
import itertools
import numpy as np
from scipy.optimize import minimize


def Hs(p):
    p = np.asarray(p).ravel(); p = p[p > 1e-300]; return float(-(p * np.log2(p)).sum())


def sm(v):
    v = v - v.max(); e = np.exp(v); return e / e.sum()


def build(f, m, k):
    words = list(itertools.product(range(m), repeat=k)); idx = {w: i for i, w in enumerate(words)}
    n = len(words); M = np.zeros((n, n, n))
    for a in words:
        for b in words:
            M[idx[a], idx[b], idx[tuple(f(x, y) for x, y in zip(a, b))]] = 1.0
    return M


def tin(p1, p2, M, lam, k):
    J = p1[:, None, None] * p2[None, :, None] * M
    return (lam * (Hs(J.sum((0, 1))) + Hs(p1) - Hs(J.sum(1))) + Hs(p2)) / k


def best(M, lam, k, restarts, seed):
    n = M.shape[0]; rng = np.random.default_rng(seed); b = -1
    for _ in range(restarts):
        r = minimize(lambda z: -tin(sm(z[:n]), sm(z[n:]), M, lam, k), rng.normal(scale=2, size=2 * n),
                     method='L-BFGS-B', options=dict(maxiter=5000))
        b = max(b, -r.fun)
    return b


for name, f, m, K in (("AND", lambda x, y: x * y, 2, 3), ("MUL3", lambda x, y: (x * y) % 3, 3, 2)):
    for lam in (1.25, 1.5, 2.0, 3.0):
        vals = [best(build(f, m, k), lam, k, 12 if k < 3 else 6, 10 * k) for k in range(1, K + 1)]
        print(f"{name} lam={lam}: " + "  ".join(f"V{k+1}={v:.7f}" for k, v in enumerate(vals))
              + f"   max(V_k)-V_1 = {max(vals) - vals[0]:+.1e}", flush=True)
