"""Checks on 2026-12-03-codex-scheduled.md (binary linear list decoding with prescribed disjoint parity checks).
(1) Claim 1, coset-count side: for U_n = kernel of m = a n disjoint weight-w checks (here a = 1/w, all coordinates
    covered), max over cosets c + U_n of (1/n) log2 #{x in c + U_n : wt(x) <= p n} should tend to h(p) + Delta - a with
    Delta = min_q [D(p||q) + a log2(1 + (1-2q)^w)]  (this is the list exponent at R = 1 - a, i.e. h + Delta - a).
    Exact count by polynomial products E(x)^{m-r} O(x)^r (E/O = even/odd block weight enumerators), max over r,
    float coefficients with an exponential tilt and a running log-scale; 3-point extrapolation in (log n/n, 1/n); n up to 3000.
(2) Claim 2 sandwich: a log2(1+rho^w) - a^2 w^2 rho^{2w-2} / (2 ln2 (1+rho^w)^2) <= Delta(a, w) <= a log2(1+rho^w)
    on a grid (p, w, a <= 1/w)."""
import math, numpy as np
from scipy.optimize import minimize_scalar
def h(p): return -p*math.log2(p) - (1-p)*math.log2(1-p)
def D(p, q): return p*math.log2(p/q) + (1-p)*math.log2((1-p)/(1-q))
def Delta(p, a, w):
    r = minimize_scalar(lambda q: D(p, q) + a*math.log2(1 + (1-2*q)**w), bounds=(1e-9, 0.5), method='bounded', options=dict(xatol=1e-12))
    return min(r.fun, a*math.log2(1 + (1-2*p)**w))
def polypow(P, e):
    """P^e as (coeffs normalized, log2 scale)"""
    res, lres = np.array([1.0]), 0.0; base, lb = P.copy(), 0.0
    while e:
        if e & 1:
            res = np.convolve(res, base); s = res.max(); res /= s; lres += lb + math.log2(s)
        e >>= 1
        if e:
            base = np.convolve(base, base); s = base.max(); base /= s; lb = 2*lb + math.log2(s)
    return res, lres
def max_coset_exponent(n, w, p):
    m = n//w
    t = p/(1-p)      # exponential tilt so that coefficients near weight p n dominate (avoids underflow)
    E = np.array([math.comb(w, j)*t**j if j % 2 == 0 else 0 for j in range(w+1)], float)
    O = np.array([math.comb(w, j)*t**j if j % 2 == 1 else 0 for j in range(w+1)], float)
    best = -np.inf; K = int(math.floor(p*n))
    for r in range(0, m+1, max(1, m//200)):
        A, la = polypow(E, m - r); B, lb = polypow(O, r)
        C = np.convolve(A, B)[:K+1]; j = np.nonzero(C > 0)[0]
        if len(j) == 0: continue
        lt = np.log2(C[j]) - j*math.log2(t); mx = lt.max(); tot = mx + math.log2(np.sum(2**(lt - mx)))
        best = max(best, (tot + la + lb)/n)
    return best
print("(1) coset count exponent vs h(p) + Delta - a  (a = 1/w)")
for w in (2, 3, 5):
    for p in (0.1, 0.25, 0.4):
        a = 1/w; target = h(p) + Delta(p, a, w) - a
        vals = [max_coset_exponent(n, w, p) for n in (300*w, 600*w, 1200*w)]
        ns = np.array([300*w, 600*w, 1200*w], float)
        # fit v = L - c log2(n)/n - d/n through the three points
        Amat = np.c_[np.ones(3), -np.log2(ns)/ns, -1/ns]; L = np.linalg.solve(Amat, np.array(vals))[0]
        print(f"  w={w} p={p}: exact n={300*w},{600*w},{1200*w}: " + ", ".join(f"{v:.5f}" for v in vals) + f";  extrapolated {L:.5f};  limit formula {target:.5f}", flush=True)
print("(2) sandwich on Delta")
worst = np.inf
for p in np.linspace(0.02, 0.48, 24):
    rho = 1 - 2*p
    for w in range(2, 25):
        for a in np.linspace(0.01, 1, 12)/w:
            d = Delta(p, a, w); up = a*math.log2(1 + rho**w)
            lo = up - a*a*w*w*rho**(2*w-2)/(2*math.log(2)*(1 + rho**w)**2)
            worst = min(worst, d - lo, up - d)
print(f"  min over grid of min(Delta - lower, upper - Delta) = {worst:.3e}  (>= 0 means the sandwich holds on the grid)")
