"""Numerical search: does 2-letter Berger-Tung (test channels U_j | X_j^2, |U_j|<=K) beat the
single-letter BT hull for DSBS(p) at symmetric distortions?  Lagrangian form:
   L2(lam) = min (1/2) I(X^2;U1U2) + lam * (mean of the 4 per-letter Hamming distortions)
   L1(lam) = min_T [BT1hull(T) + lam*T]   (single-letter, from btpts + analytic families)
A value L2 < L1 (beyond optimizer noise) would be a candidate counterexample to BT tightness.
Usage: python bt_two_letter_search.py p lam K restarts seed"""
import sys, itertools, numpy as np
from scipy.optimize import minimize
p, lam, K, NR, seed = float(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
rng = np.random.default_rng(seed)
P1 = np.array([[(1-p)/2, p/2], [p/2, (1-p)/2]])            # P(x1,x2)
# block source: index x1pair = 2*x1a+x1b, x2pair = 2*x2a+x2b
P = np.zeros((4, 4))
for x1a, x1b, x2a, x2b in itertools.product(range(2), repeat=4):
    P[2*x1a+x1b, 2*x2a+x2b] = P1[x1a, x2a] * P1[x1b, x2b]
bits = np.array([[0, 0], [0, 1], [1, 0], [1, 1]])
def ent(v):
    v = v[v > 1e-300]; return -(v*np.log2(v)).sum()
def evaluate(th):
    W1 = th[:4*K].reshape(4, K); W2 = th[4*K:].reshape(4, K)
    W1 = np.exp(W1 - W1.max(1, keepdims=True)); W1 /= W1.sum(1, keepdims=True)
    W2 = np.exp(W2 - W2.max(1, keepdims=True)); W2 /= W2.sum(1, keepdims=True)
    J = np.einsum('ab,au,bv->abuv', P, W1, W2)                # P(x1pair,x2pair,u1,u2)
    Puv = J.sum((0, 1))
    S = ent(Puv.ravel()) - (P.sum(1)*np.array([ent(W1[i]) for i in range(4)])).sum() \
        - (P.sum(0)*np.array([ent(W2[i]) for i in range(4)])).sum()
    Dsum = 0.0
    for t in range(2):   # letters a,b of source 1
        m = np.stack([J[bits[:, t] == x].sum((0, 1)) for x in range(2)])   # P(x1_t, u1,u2)
        Dsum += m.min(0).sum()
    for t in range(2):
        m = np.stack([J[:, bits[:, t] == x].sum((0, 1)) for x in range(2)])
        Dsum += m.min(0).sum()
    return S/2, Dsum/4
def obj(th):
    S, D = evaluate(th); return S + lam*D
best = None
for r in range(NR):
    th0 = rng.normal(size=8*K)*rng.choice([0.5, 2, 5])
    res = minimize(obj, th0, method='L-BFGS-B')
    res = minimize(obj, res.x, method='Nelder-Mead', options={'maxiter': 4000, 'fatol': 1e-12, 'xatol': 1e-9})
    if best is None or res.fun < best.fun: best = res
S, D = evaluate(best.x)
print(f"p={p} lam={lam} K={K}: L2={best.fun:.7f}  (S={S:.6f}, T={D:.6f})")
