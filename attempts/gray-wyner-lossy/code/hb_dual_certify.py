"""Rigorous dual certificate: lower bound on the two-decoder Heegard-Berger inner bound
R_HB(D1, D2) for X ~ Bern(1/2), Z1 = BEC(E)(X), Z2 = BSC(P)(X), Hamming distortion.

Weak duality (Claim 1 of 2026-12-08-claude-opus-5-5-hb-dual-certificate.md): for every
lam in [0,1], mu1, mu2 >= 0 and every pair of CONVEX functions L_j <= G_j on [0,1],
    R_HB(D1,D2) >= lam*E + (1-lam)*h(P) - mu1*D1 - mu2*D2 + conv(Phi)(1/2),
    Phi(q) = (1-lam) H1(q) + lam H2(q) + L1(q) + L2(q),
    G_j(r) = -H_j(r) + mu_j e_j(r).
Certificate:
  * L_j = (lower hull of G_j sampled on a grid) - s_j : convex, piecewise affine with all
    breakpoints at grid points.  L_j <= G_j is checked cell by cell: on a grid cell G_j - L_j
    is CONVEX (H_j concave, e_j affine on the cell because its kinks P, 1/2, 1-P are grid
    points), so its minimum on [a,b] is bounded below by the tangent-line bound at a, b.
  * On each cell Phi is CONCAVE (H_j concave, L_j affine), so an affine m with m <= Phi at all
    grid points satisfies m <= Phi on [0,1]; hence conv(Phi)(1/2) >= m(1/2).
All certificate inequalities are evaluated in Python `decimal` at 60 significant digits
(ln is correctly rounded there); a 1e-40 margin absorbs all rounding.  Floats are used only
to *find* the certificate (hull vertices); every float is converted exactly to Decimal.
Usage: python3 hb_dual_certify.py [D] [mu1] [mu2] [lam]
"""
import math
import sys
from decimal import Decimal as Dm, getcontext

import numpy as np

getcontext().prec = 60
E, P = Dm("0.45"), Dm("0.11")
D = Dm(sys.argv[1]) if len(sys.argv) > 1 else Dm("0.05")
MU1 = Dm(sys.argv[2]) if len(sys.argv) > 2 else Dm("0.934")
MU2 = Dm(sys.argv[3]) if len(sys.argv) > 3 else Dm("2.6523")
LAM = Dm(sys.argv[4]) if len(sys.argv) > 4 else Dm("0")
D1 = D2 = D
NGRID = 20000
MARGIN = Dm("1e-40")
LN2 = Dm(2).ln()
ONE, ZERO, HALF = Dm(1), Dm(0), Dm("0.5")


def lg(x):
    return x.ln() / LN2


def eta(x):  # -x log2 x, eta(0) = 0
    return ZERO if x == 0 else -x * lg(x)


def h(x):
    return eta(x) + eta(ONE - x)


def dh(x):  # h'(x), x in (0,1)
    return lg((ONE - x) / x)


def star(a, b):
    return a * (ONE - b) + (ONE - a) * b


HP = h(P)


def H1(r):
    return E * h(r)


def H2(r):
    return h(r) + HP - h(star(r, P))


def dH1(r):
    return E * dh(r)


def dH2(r):
    return dh(r) - (ONE - 2 * P) * dh(star(r, P))


def e1_slope(a, b):  # e1(r) = E*min(r,1-r); slope on cell [a,b] (kink 1/2 is a grid point)
    return E if b <= HALF else -E


def e2_slope(a, b):  # e2 = r on [0,P], P on [P,1-P], 1-r on [1-P,1]
    if b <= P:
        return ONE
    if a >= ONE - P:
        return -ONE
    return ZERO


def e1(r):
    return E * min(r, ONE - r)


def e2(r):
    return min(r * (ONE - P), (ONE - r) * P) + min(r * P, (ONE - r) * (ONE - P))


# ---------- grid (sin^2 spacing, kinks included) ----------
th = np.linspace(0.0, math.pi / 2, NGRID + 1)
gf = set(float(v) for v in np.sin(th) ** 2)
gf |= {0.0, 1.0, 0.5}
grid = sorted(Dm(v) for v in gf if 0.0 <= v <= 1.0)
grid += [P, ONE - P]
grid = sorted(set(grid))
assert grid[0] == 0 and grid[-1] == 1 and HALF in grid and P in grid and ONE - P in grid
n = len(grid)


def lower_hull_idx(xs, ys):
    hull = []
    for i in range(len(xs)):
        while len(hull) >= 2:
            i1, i2 = hull[-2], hull[-1]
            if (ys[i2] - ys[i1]) * (xs[i] - xs[i1]) >= (ys[i] - ys[i1]) * (xs[i2] - xs[i1]):
                hull.pop()
            else:
                break
        hull.append(i)
    return hull


def hull_values(xs, ys):
    """Values at every grid point of the PL interpolant through the lower-hull vertices
    (exact Decimal arithmetic; convex by construction)."""
    idx = lower_hull_idx(xs, ys)
    out = [None] * len(xs)
    for k in range(len(idx) - 1):
        i, j = idx[k], idx[k + 1]
        sl = (ys[j] - ys[i]) / (xs[j] - xs[i])
        for t in range(i, j + 1):
            out[t] = ys[i] + sl * (xs[t] - xs[i])
    return out, idx


def certify_level1(Hf, dHf, ef, eslope, mu):
    ys = [-Hf(r) + mu * ef(r) for r in grid]
    Lv, idx = hull_values(grid, ys)
    worst = None
    for k in range(n - 1):
        a, b = grid[k], grid[k + 1]
        sig = (Lv[k + 1] - Lv[k]) / (b - a)
        pa, pb = ys[k] - Lv[k], ys[k + 1] - Lv[k + 1]   # phi = G - Lhull at a, b
        es = mu * eslope(a, b)
        db = -dHf(b) + es - sig if b < 1 else None
        da = -dHf(a) + es - sig if a > 0 else None
        if da is not None and da >= 0:
            m = pa
        elif db is not None and db <= 0:
            m = pb
        elif da is None:          # a = 0: only the tangent at b is usable (db > 0)
            m = pb - db * (b - a)
        elif db is None:          # b = 1: only the tangent at a (da < 0)
            m = pa + da * (b - a)
        else:                     # da < 0 < db: intersection of the two tangent lines
            rs = (pb - pa + da * a - db * b) / (da - db)
            m = pa + da * (rs - a)
        m = min(m, pa, pb)
        worst = m if worst is None else min(worst, m)
    s = max(ZERO, -worst) + MARGIN
    L = [v - s for v in Lv]
    return L, s, len(idx)


L1, s1, nh1 = certify_level1(H1, dH1, e1, e1_slope, MU1)
L2, s2, nh2 = certify_level1(H2, dH2, e2, e2_slope, MU2)
Phi = [(ONE - LAM) * H1(q) + LAM * H2(q) + L1[i] + L2[i] for i, q in enumerate(grid)]
idx = lower_hull_idx(grid, Phi)
ih = grid.index(HALF)
# bracketing hull vertices around 1/2
ia = max(i for i in idx if i <= ih)
ib = min(i for i in idx if i >= ih)
if ia == ib:
    ib = idx[idx.index(ia) + 1]
sl = (Phi[ib] - Phi[ia]) / (grid[ib] - grid[ia])
mvals = [Phi[ia] + sl * (q - grid[ia]) for q in grid]
viol = max(mvals[i] - Phi[i] for i in range(n))
c = mvals[ih] - max(viol, ZERO) - MARGIN   # shift m down if needed (it is not)
bound = LAM * E + (ONE - LAM) * HP - MU1 * D1 - MU2 * D2 + c

# Wyner-Ziv benchmarks
WZ1 = E * (ONE - h(D / E))
# WZ2 upper bound: time-share BSC(beta) test channel with the zero-rate point (P, 0)
best = None
for k in range(1, 2000):
    beta = D * Dm(k) / Dm(2000)
    th_ = (P - D) / (P - beta)
    val = th_ * (h(star(P, beta)) - h(beta))
    best = val if best is None else min(best, val)
print(f"grid points {n}; hull vertices G1:{nh1} G2:{nh2}")
print(f"slacks s1 = {float(s1):.3e}, s2 = {float(s2):.3e}; level-2 violation {float(viol):.3e}")
print(f"D1=D2={D}, lam={LAM}, mu1={MU1}, mu2={MU2}")
print(f"CERTIFIED: R_HB(D,D) >= {bound:.12f}")
print(f"WZ1(D) = {WZ1:.12f}   WZ2(D) <= {best:.12f} (explicit test channel)")
print(f"certified gap  R_HB - max(WZ1,WZ2) >= {(bound - max(WZ1, best)):.6f}")
