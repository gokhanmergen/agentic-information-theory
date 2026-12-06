"""Numerics for the Korner-Marton state channel W_q (2026-12-03-codex-attack-two-observer.md):
- full-rate frontier R2_min(R1) = 1 + R1 - F_q^{-1}(R1) versus the cut-set requirement R2 >= 1;
- the Claim-2 upper bound on C at rate pairs off the frontier: largest r in [0,1] such that some u
  satisfies r <= R2, F(u) <= R1 + b(r), F(u) - u <= R2 - r + b(r);
- the Claim-3 achievable rate: max over u of min(1, R2 - F(u) + u) subject to F(u) <= R1."""
import numpy as np
from scipy.optimize import brentq
h = lambda x: 0.0 if x <= 0 or x >= 1 else -x*np.log2(x) - (1-x)*np.log2(1-x)
hinv = lambda y: 0.0 if y <= 0 else (0.5 if y >= 1 else brentq(lambda d: h(d) - y, 0, 0.5, xtol=1e-15))
def F(u, q): d = hinv(u); return h(q + (1-2*q)*d)
def b(r): return h(min(0.5, np.sqrt(np.log(2)/2*(1-r))))
us = np.linspace(0, 1, 20001)
def upper(q, R1, R2):
    Fu = np.array([F(u, q) for u in us])
    def feas(r): return r <= R2 and np.any((Fu <= R1 + b(r)) & (Fu - us <= R2 - r + b(r)))
    lo, hi = 0.0, 1.0
    if feas(1.0): return 1.0
    for _ in range(60):
        m = (lo+hi)/2; lo, hi = (m, hi) if feas(m) else (lo, m)
    return lo
def lower(q, R1, R2):
    Fu = np.array([F(u, q) for u in us]); ok = Fu <= R1
    return max(0.0, min(1.0, R2, np.max(np.where(ok, R2 - Fu + us, -1)))) if ok.any() else 0.0
q = 1/16
print(f"q={q}: h(q)={h(q):.5f}")
print("full-rate frontier R2_min(R1):")
for R1 in [h(q), 0.4, 0.5, 0.6, 0.8, 0.95, 1.0]:
    u = brentq(lambda t: F(t, q) - R1, 0, 1) if R1 < 1 else 1.0
    print(f"  R1={R1:.4f}  R2_min = {1 + R1 - u:.5f}   (cut-set needs only 1)")
print("capacity bounds at R2 = 1 (cut-set gives 1 for R1 >= h(q) - ... ):")
for R1 in [0.35, 0.5, 0.7, 0.9]:
    print(f"  R1={R1}: achievable >= {lower(q, R1, 1.0):.5f},  Claim-2 upper <= {upper(q, R1, 1.0):.5f}")
