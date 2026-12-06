"""Certified parity witness: P_X uniform on {0,1}, channels W_j given by first columns
(0.1,0.6), (0.6,0.3), (0.6,0.2) (i.e. W_j(0|0), W_j(0|1)), weights w = (-1, 3, 2, 2).
(i) exact value of the n=2 point h(2, X1 xor X2);
(ii) rigorous upper bound on the single-auxiliary value s1(w) = concave envelope of
     phi(q) = w0 h(q) + sum_j w_j h(q W_j(0|0) + (1-q) W_j(0|1))  at q = 1/2,
     via an affine majorant l(q) >= phi(q) verified on 200000 intervals with monotone interval bounds of h."""
import numpy as np
from fractions import Fraction as Fr
h = lambda t: 0.0 if t <= 0 or t >= 1 else -t*np.log2(t) - (1-t)*np.log2(1-t)
P = np.array([0.5, 0.5]); a = [(0.1, 0.6), (0.6, 0.3), (0.6, 0.2)]; w = [-1, 3, 2, 2]
Ws = [np.array([[x, 1-x], [y, 1-y]]) for x, y in a]
def H(p): p = p[p > 0]; return float(-(p*np.log2(p)).sum())
T = np.kron(P, P); val = 0
for grp in ([0, 3], [1, 2]):
    pu = T[grp].sum(); q = np.zeros(4); q[grp] = T[grp]/pu
    val += pu*(w[0]*H(q) + sum(w[j+1]*H(q@np.kron(W, W)) for j, W in enumerate(Ws)))
val /= 2
print(f"parity point at n=2:  w.h = {val:.6f}")
phi = lambda q: w[0]*h(q) + sum(w[j+1]*h(q*x + (1-q)*y) for j, (x, y) in enumerate(a))
# numerical envelope and supporting line at 1/2
g = np.linspace(0, 1, 200001); v = np.array([phi(q) for q in g])
best = None
for s in np.linspace(-6, 6, 2401):          # slope of the majorant; intercept = max(v - s g)
    c = np.max(v - s*g); val_half = c + s*0.5
    if best is None or val_half < best[0]: best = (val_half, s, c)
L, s, c = best
# rigorous check of l(q) = c + s q + margin >= phi(q) on intervals [g_i, g_{i+1}]
def hmax(lo, hi):   # max of h on [lo,hi]
    return 1.0 if lo <= 0.5 <= hi else max(h(lo), h(hi))
def hmin(lo, hi): return min(h(lo), h(hi))
margin = 0.0
for i in range(len(g) - 1):
    lo, hi = g[i], g[i+1]
    ub = w[0]*hmin(lo, hi)            # w0 < 0
    for j, (x, y) in enumerate(a):
        t1, t2 = sorted((lo*x + (1-lo)*y, hi*x + (1-hi)*y))
        ub += w[j+1]*hmax(t1, t2)     # w_j > 0
    need = ub - (c + s*lo if s >= 0 else c + s*hi)   # min of line on interval
    margin = max(margin, need)
print(f"single-auxiliary s1(w) <= {L + margin:.6f}  (line slope {s:.3f}; interval excess {margin:.2e})")
print(f"certified gap >= {val - (L + margin):.6f} bits per letter")
