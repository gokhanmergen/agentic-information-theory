"""Illustration for 2026-12-08-claude-opus-5-5-near-more-capable.md.

Instance: source DSBS(q) (U fair, V = U xor Bern(q)); receiver 1 (wants U) sees
BEC(e), receiver 2 (wants V) sees BSC(p).  For e <= h(p) receiver 1 is more
capable and rho* = Gamma0 (Kramer-Liang-Shamai 2009, Thm 4).  For e > h(p) the
theorem of the attempt gives Gamma0 <= rho* <= Gamma0 + D, with
D = min(F3(e - h(p)), F2(p' - p)) / H(U,V), where h(p') = e.

Gamma0 = max_{p(w,x)} min{ I(W;Y2)/H(V), (I(W;Y2)+I(X;Y1|W))/H(UV), I(X;Y1)/H(UV) }
is computed by floating-point multistart search over |W| = 3 (support-lemma bound
|X|+1 = 3).  This is NOT a certified computation: the search value is a lower
estimate of Gamma0 (each evaluated p(w,x) is a valid achievable point up to
floating-point rounding), and only illustrates the size of the window D.
Run: python3 near_more_capable_gap.py   (numpy + scipy; seed fixed)
"""
import numpy as np
from scipy.optimize import minimize, brentq

LOG = np.log2


def h(x):
    x = np.clip(x, 1e-300, 1 - 1e-16)
    return float(-x * LOG(x) - (1 - x) * LOG(1 - x)) if 0 < x < 1 else 0.0


def H(pv):
    pv = np.asarray(pv, float)
    pv = pv[pv > 0]
    return float(-(pv * LOG(pv)).sum())


def F(b, d):  # F_b(delta) = h(theta) + theta log2(b-1), theta = min(delta, 1-1/b)
    t = min(d, 1 - 1 / b)
    return h(t) + t * LOG(b - 1)


def gamma0_terms(pw, px_w, e, p):
    # px_w[w] = P(X=1 | W=w); receiver1 BEC(e), receiver2 BSC(p)
    pw = np.asarray(pw)
    a = px_w
    px1 = float((pw * a).sum())
    # I(X;Y1) for BEC = (1-e) H(X); I(X;Y1|W) = (1-e) H(X|W)
    IXY1 = (1 - e) * h(px1)
    IXY1_W = (1 - e) * float(sum(pw[i] * h(a[i]) for i in range(len(pw))))
    # I(W;Y2) = H(Y2) - H(Y2|W)
    y = lambda t: t * (1 - p) + (1 - t) * p
    IWY2 = h(y(px1)) - float(sum(pw[i] * h(y(a[i])) for i in range(len(pw))))
    return IWY2, IXY1_W, IXY1


def gamma0(q, e, p, starts=200, seed=1):
    HV = 1.0
    HUV = 1.0 + h(q)
    rng = np.random.default_rng(seed)

    def val(z):
        w = np.exp(z[:3]); w /= w.sum()
        a = 1 / (1 + np.exp(-np.clip(z[3:], -700, 700)))
        IWY2, IXY1_W, IXY1 = gamma0_terms(w, a, e, p)
        return min(IWY2 / HV, (IWY2 + IXY1_W) / HUV, IXY1 / HUV)

    best = 0.0
    for _ in range(starts):
        z0 = rng.normal(size=6) * 2
        r = minimize(lambda z: -val(z), z0, method="Nelder-Mead",
                     options={"xatol": 1e-10, "fatol": 1e-12, "maxiter": 4000})
        best = max(best, -r.fun)
    return best, HUV


if __name__ == "__main__":
    q, p = 0.11, 0.1
    hp = h(p)
    print(f"source DSBS(q={q}), H(U,V)={1+h(q):.6f}; channel BSC(p={p}), h(p)={hp:.6f}")
    for e in [0.40, hp, 0.48, 0.50, 0.55]:
        g, HUV = gamma0(q, e, p)
        if e <= hp + 1e-15:
            print(f"e={e:.6f}: more capable, rho* = Gamma0 ~= {g:.6f}")
            continue
        d1 = F(3, e - hp)
        pprime = brentq(lambda t: h(t) - e, 1e-12, 0.5)
        d2 = F(2, pprime - p)
        D = min(d1, d2) / HUV
        print(f"e={e:.6f}: Gamma0 ~= {g:.6f}, D = min({d1:.5f},{d2:.5f})/H(UV) = {D:.6f}"
              f"  => rho* in [{g:.6f}, {g + D:.6f}]")
