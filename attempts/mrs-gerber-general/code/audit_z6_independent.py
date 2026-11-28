"""Independent numerical audit of the Z/6Z Mrs. Gerber counterexample.

Written from scratch (does not import or reuse attempts/mrs-gerber-general/code/).
Checks:
  (a) the scalar inequality 9/(8 ln 2) < 1/(log2 3 - 1) in 60-digit decimal arithmetic;
  (b) the two endpoint witnesses (exact entropies, exact convolution);
  (c) the three Delta_3 lemmas used for the global lower bound, on a dense grid;
  (d) multistart local minimisation of f_6(v, v) at v = log2 3 - 1/100 (heuristic upper
      estimate of the infimum; corroborates, does not prove, the lower bound);
  (e) the size of the non-convexity at v = 1.35 (heuristic).
"""
import math
import sys
from decimal import Decimal, getcontext

import numpy as np
from scipy.optimize import minimize

getcontext().prec = 60


def H(p):
    p = np.asarray(p, dtype=float)
    p = p[p > 0]
    return float(-(p * np.log2(p)).sum())


def conv(p, q):
    n = len(p)
    r = np.zeros(n)
    for i in range(n):
        for j in range(n):
            r[(i + j) % n] += p[i] * q[j]
    return r


# (a) scalar inequality ------------------------------------------------------
ln2 = Decimal(2).ln()
ln3 = Decimal(3).ln()
log2_3 = ln3 / ln2
lhs = Decimal(9) / (Decimal(8) * ln2)
rhs = Decimal(1) / (log2_3 - 1)
print("(a) 9/(8 ln2) =", +lhs)
print("    1/(log2 3 - 1) =", +rhs)
print("    gap (rhs-lhs) =", +(rhs - lhs), "->", rhs > lhs)
eps = Decimal(1) / Decimal(100)
print("    violation lower bound at eps=1/100 (bits):", +((rhs - lhs) * eps * eps))

L3 = math.log2(3)
e = 0.01
v = L3 - e
lam = e / (L3 - 1)

# (b) endpoint witnesses -----------------------------------------------------
# theta in (0, 1/2) with h2(theta) = v - 1, by bisection
def h2(t):
    return 0.0 if t in (0.0, 1.0) else -t * math.log2(t) - (1 - t) * math.log2(1 - t)

lo, hi = 1e-15, 0.5
for _ in range(200):
    mid = (lo + hi) / 2
    if h2(mid) < v - 1:
        lo = mid
    else:
        hi = mid
th = lo
P1 = np.array([.5, 0, 0, .5, 0, 0])
Q1 = np.array([(1 - th) / 2, th / 2, 0, (1 - th) / 2, th / 2, 0])
print("(b) u1 witness: H(P)=%.12f H(Q)=%.12f (v=%.12f) H(P*Q)=%.12f" % (H(P1), H(Q1), v, H(conv(P1, Q1))))
# x in (1/3,1) with H(x,(1-x)/2,(1-x)/2) = v
lo, hi = 1 / 3, 1 - 1e-15
for _ in range(200):
    mid = (lo + hi) / 2
    if H([mid, (1 - mid) / 2, (1 - mid) / 2]) > v:
        lo = mid
    else:
        hi = mid
x = lo
P2 = np.array([1 / 3, 0, 1 / 3, 0, 1 / 3, 0])
Q2 = np.array([x, 0, (1 - x) / 2, 0, (1 - x) / 2, 0])
print("    u2 witness: H(P)=%.12f (log2 3=%.12f) H(Q)=%.12f H(P*Q)=%.12f" % (H(P2), L3, H(Q2), H(conv(P2, Q2))))
secant = lam * v + (1 - lam) * L3
print("    secant at u=v: %.12f  (= log2 3 - %.4e)" % (secant, L3 - secant))

# (c) Delta_3 lemmas on a grid -----------------------------------------------
def t3(p):
    return (3 * (p ** 2).sum(axis=-1) - 1) / 2

N = 1200
a = np.linspace(0, 1, N + 1)
A, B = np.meshgrid(a, a, indexing="ij")
mask = A + B <= 1 + 1e-12
pts = np.stack([A[mask], B[mask], np.clip(1 - A[mask] - B[mask], 0, 1)], axis=-1)
with np.errstate(divide="ignore", invalid="ignore"):
    Hs = -np.nansum(np.where(pts > 0, pts * np.log2(pts), 0.0), axis=-1)
T = t3(pts)
m1 = (T - 0.75 * (L3 - Hs)).max()
m2 = (T - (1 / 25 + 0.7 * (L3 - Hs))).max()
m3a = (L3 - np.log2(1 + 2 * T) - Hs).max()
m3b = (4 / 3 * (1 - T) - Hs).max()
print("(c) grid points:", len(pts))
print("    Lemma1  max[t - 3/4 (log3 - H)]          = %.3e (should be <= 0)" % m1)
print("    Lemma2  max[t - 1/25 - 7/10 (log3 - H)]  = %.3e (should be <= 0)" % m2)
print("    Lemma3a max[log3 - log2(1+2t) - H]       = %.3e (should be <= 0)" % m3a)
print("    Lemma3b max[4/3 (1-t) - H]               = %.3e (should be <= 0)" % m3b)
# multiplicativity spot check
rng = np.random.default_rng(12345)
worst = 0.0
for _ in range(2000):
    p = rng.dirichlet(np.ones(3)); q = rng.dirichlet(np.ones(3))
    worst = max(worst, abs(t3(conv(p, q)) - t3(p) * t3(q)))
print("    max |t(p*q) - t(p)t(q)| over 2000 random pairs = %.2e" % worst)


# (d)/(e) multistart minimisation of f_6(u, v) -------------------------------
def softmax(z):
    z = z - z.max()
    w = np.exp(z)
    return w / w.sum()


def f6_upper(u, vv, starts=400, seed=0):
    """Heuristic: min H(X+Y) s.t. H(X) >= u, H(Y) >= vv, by SLSQP from many starts."""
    rng = np.random.default_rng(seed)
    best = (np.inf, None)
    eps_ = 1e-12

    def unpack(z):
        return softmax(z[:6]), softmax(z[6:])

    def obj(z):
        p, q = unpack(z)
        return H(np.maximum(conv(p, q), eps_))

    cons = [
        {"type": "ineq", "fun": lambda z: H(np.maximum(unpack(z)[0], eps_)) - u},
        {"type": "ineq", "fun": lambda z: H(np.maximum(unpack(z)[1], eps_)) - vv},
    ]
    for s in range(starts):
        # mix of random and subgroup-seeded starts
        z0 = rng.normal(scale=3.0, size=12)
        if s % 4 == 1:  # H3-supported seeds
            z0[[1, 3, 5]] -= 8; z0[[7, 9, 11]] -= 8
        if s % 4 == 2:  # H2-invariant seeds
            z0[3:6] = z0[0:3]; z0[9:12] = z0[6:9]
        res = minimize(obj, z0, method="SLSQP", constraints=cons,
                       options={"maxiter": 500, "ftol": 1e-13})
        p, q = unpack(res.x)
        if H(p) >= u - 1e-7 and H(q) >= vv - 1e-7 and res.fun < best[0]:
            best = (res.fun, (p, q))
    return best


starts = int(sys.argv[1]) if len(sys.argv) > 1 else 300
fvv, (p, q) = f6_upper(v, v, starts=starts)
print("(d) heuristic f_6(v,v) ~= %.10f = log2 3 - %.4e;  rigorous LB = log2 3 - %.4e;  secant = log2 3 - %.4e"
      % (fvv, L3 - fvv, float(lhs) * e * e, L3 - secant))
print("    minimiser p =", np.round(p, 5), " q =", np.round(q, 5))
print("    predicted H3-branch value log2 3 - ln2*eps^2 = log2 3 - %.4e" % (math.log(2) * e * e))

vv = 1.35
f1 = f6_upper(1.0, vv, starts=starts)[0]
f2 = f6_upper(L3, vv, starts=starts)[0]
um = (1 + L3) / 2
fm = f6_upper(um, vv, starts=starts)[0]
print("(e) v=1.35: f(1)~%.6f f(log2 3)~%.6f f(mid)~%.6f  bump = f(mid) - chord = %.6f"
      % (f1, f2, fm, fm - (f1 + f2) / 2))
