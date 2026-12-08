"""Numerical brackets on W_B = (X, BEC(9/20), BSC(11/100)) implied by the V-sandwich theorem.
Lower bounds: h13(t,a3) (superposition to receivers 1,3, symmetric aux, optimal by MGL since X >=ln BSC)
              h23(a2,a3) (El Gamal region for BEC(9/20) >=mc BSC(11/100), symmetric binary aux scan
              -- a lower estimate of the true support, not a certified value).
Upper bound:  h23(a2,a3) + a2 d*(a1/a2) with d* from vsandwich_wb_certificate.py (LP, numerical).
"""
import numpy as np
def h(x):
    x = np.clip(x, 1e-300, 1 - 1e-16); return -x*np.log2(x) - (1-x)*np.log2(1-x)
p, tau = 0.11, 0.55
q = np.linspace(0, 0.5, 200001)
pq = p*(1-q) + (1-p)*q
def h13(t, a3): return np.max(t*h(q) + a3*(1 - h(pq)))
def h23(a2, a3):
    A0 = 1 - h(pq); B0 = tau*h(q); L = np.minimum(A0 + B0, tau)
    return np.max(np.maximum(a3*A0 + a2*(L - A0), a2*L))
# diagonal alpha = (t,1,1): threshold where h13(t,1) reaches C2 = 0.55
lo, hi = 0.3, 0.55
for _ in range(60):
    mid = (lo+hi)/2
    (lo, hi) = (mid, hi) if h13(mid, 1) < tau else (lo, mid)
print("h23(1,1) =", h23(1, 1), "; t0 with h13(t0,1)=0.55: t0 ~", round(lo, 5))
print("h13(0.55,1) =", h13(0.55, 1))
print("h23(1,51/50) ~", h23(1, 1.02), " h13(1/2,51/50) ~", h13(0.5, 1.02))
