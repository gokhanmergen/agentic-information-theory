"""Numerical search for laws X on F_2^n (n = 2..5) maximizing  r(X) = min_H d[X; U_H] / d[X; X]  (bits), with
d[X;U_H] = H(X mod H) + (1/2) log2|H| - (1/2) H(X)  and  d[X;X] = H(X + X') - H(X).  Known: sup r >= 1.1707
(Bernoulli with h(p) = 1/2); the conjecture asks whether sup r <= 2 (C_* = 2).  Method: all subspaces of F_2^n enumerated
(via reduced row echelon bases), softmax parameterisation, Nelder-Mead + random restarts and structured starts.
seed 0."""
import itertools, numpy as np
from scipy.optimize import minimize
rng = np.random.default_rng(0)
def subspaces(n):
    vecs = range(1 << n); S = {frozenset([0])}
    frontier = [frozenset([0])]
    while frontier:
        new = []
        for V in frontier:
            for v in vecs:
                if v in V: continue
                W = frozenset(V | {u ^ v for u in V})
                if W not in S: S.add(W); new.append(W)
        frontier = new
    out = []
    for V in S:
        Vs = sorted(V); rep = {}
        lab = np.empty(1 << n, int); c = 0
        for x in range(1 << n):
            if x in rep: continue
            for u in Vs: rep[x ^ u] = c
            c += 1
        for x in range(1 << n): lab[x] = rep[x]
        out.append((lab, c, np.log2(len(V))))
    return out
def H(p): p = p[p > 1e-15]; return -np.sum(p*np.log2(p))
def wht(a):
    a = a.copy(); h = 1
    while h < len(a):
        for i in range(0, len(a), 2*h):
            x = a[i:i+h].copy(); y = a[i+h:i+2*h].copy(); a[i:i+h] = x + y; a[i+h:i+2*h] = x - y
        h *= 2
    return a
def ratio(p, subs):
    HX = H(p); s = wht(wht(p)**2)/len(p); dd = H(np.clip(s, 0, None)) - HX
    if dd < 1e-9: return 0.0
    m = min(H(np.bincount(lab, weights=p, minlength=c)) + 0.5*lg - 0.5*HX for lab, c, lg in subs)
    return m/dd
for n in (2, 3, 4, 5):
    subs = subspaces(n); N = 1 << n; best = (0, None)
    f = lambda z: -ratio(np.exp(z - z.max())/np.exp(z - z.max()).sum(), subs)
    starts = [rng.normal(size=N)*s for s in (0.5, 1, 2, 4) for _ in range(10 if n <= 4 else 5)]
    for z0 in starts:
        r = minimize(f, z0, method='Nelder-Mead', options=dict(maxiter=4000 if n <= 4 else 2500, xatol=1e-7, fatol=1e-10))
        if -r.fun > best[0]: best = (-r.fun, r.x)
    p = np.exp(best[1] - best[1].max()); p /= p.sum()
    print(f"n={n}: {len(subs)} subspaces; best ratio found = {best[0]:.5f}; support size (p > 1e-4) = {(p > 1e-4).sum()}; "
          f"H(X) = {H(p):.4f}", flush=True)
