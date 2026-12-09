"""Lagrangian dual (nested lower convex envelopes) of the two-decoder Heegard-Berger
inner bound for a BINARY source X ~ Bern(1/2), Z1 = BEC(e)(X), Z2 = BSC(p)(X), Hamming.

For lambda in [0,1], mu1, mu2 >= 0 (weak duality, Claim 1 of the attempt file):
  R_HB(D1,D2) >= L(lambda,mu) := lambda*H1(1/2) + (1-lambda)*H2(1/2) - mu1 D1 - mu2 D2
                                 + conv_q[ (1-lambda) H1(q) + lambda H2(q)
                                           + conv G1(q) + conv G2(q) ](1/2),
  G_j(r) = -H_j(r) + mu_j * e_j(r),
H_j(r) = H(X|Z_j) under prior Bern(r), e_j(r) = Bayes error of X from Z_j under Bern(r).
This script evaluates L on a grid (NOT rigorous) and maximizes it; the rigorous check is
hb_dual_certify.py.  Usage: python3 hb_dual_envelope.py
"""
import numpy as np
from scipy.optimize import minimize

E, P, D1, D2 = 0.45, 0.11, 0.05, 0.05
N = 4001
r = np.linspace(0.0, 1.0, N)


def h(x):
    x = np.clip(x, 0.0, 1.0)
    with np.errstate(divide="ignore", invalid="ignore"):
        t = -x * np.log2(x) - (1 - x) * np.log2(1 - x)
    return np.nan_to_num(t)


def conv_star(a, b):
    return a * (1 - b) + (1 - a) * b


H1 = E * h(r)
H2 = h(r) + h(P) - h(conv_star(r, P))
e1 = E * np.minimum(r, 1 - r)
e2 = np.minimum(r * (1 - P), (1 - r) * P) + np.minimum(r * P, (1 - r) * (1 - P))


def lower_hull(x, y):
    """Lower convex envelope of points (x,y) evaluated back on x (monotone chain)."""
    hull = []
    for i in range(len(x)):
        while len(hull) >= 2:
            i1, i2 = hull[-2], hull[-1]
            if (y[i2] - y[i1]) * (x[i] - x[i1]) >= (y[i] - y[i1]) * (x[i2] - x[i1]):
                hull.pop()
            else:
                break
        hull.append(i)
    hull = np.array(hull)
    return np.interp(x, x[hull], y[hull]), hull


def dual(params, full=False):
    lam, m1, m2 = params
    lam = min(max(lam, 0.0), 1.0)
    m1, m2 = max(m1, 0.0), max(m2, 0.0)
    c1, _ = lower_hull(r, -H1 + m1 * e1)
    c2, _ = lower_hull(r, -H2 + m2 * e2)
    F = (1 - lam) * H1 + lam * H2 + c1 + c2
    cF, hull = lower_hull(r, F)
    val = lam * E + (1 - lam) * h(P) - m1 * D1 - m2 * D2 + cF[N // 2]
    if full:
        return val, c1, c2, F, cF, hull
    return val


def wz_bsc(D):
    """Wyner-Ziv for Bern(1/2), BSC(P) side info, Hamming: lower envelope of
    g(b)=h(P*b)-h(b) on [0,D] and the point (P,0)."""
    b = np.linspace(1e-9, P, 40001)
    g = h(conv_star(P, b)) - h(b)
    best = np.inf
    for bi, gi in zip(b, g):
        if bi <= D:
            th = (P - D) / (P - bi) if P > bi else 1.0
            best = min(best, th * gi)
    return best


if __name__ == "__main__":
    best = None
    for x0 in [(0.5, 2.0, 2.0), (0.3, 3.0, 3.0), (0.7, 1.0, 4.0), (0.5, 5.0, 5.0)]:
        res = minimize(lambda t: -dual(t), x0, method="Nelder-Mead",
                       options={"xatol": 1e-7, "fatol": 1e-10, "maxiter": 4000})
        if best is None or -res.fun > -best.fun:
            best = res
        print(f"start {x0}: dual = {-res.fun:.6f} at lam,mu1,mu2 = {res.x}")
    lam, m1, m2 = best.x
    print(f"BEST dual lower bound (grid, non-rigorous) = {-best.fun:.6f} at "
          f"lam={lam:.6f} mu1={m1:.6f} mu2={m2:.6f}")
    WZ1 = E * (1 - h(np.array(D1 / E)))
    print(f"WZ1 = {float(WZ1):.6f}, WZ2 = {wz_bsc(D2):.6f}")
    val, c1, c2, F, cF, hull = dual(best.x, full=True)
    print("contact points of conv F around 1/2:", r[hull][(r[hull] > 0.0) & (r[hull] < 1.0)][:20])
