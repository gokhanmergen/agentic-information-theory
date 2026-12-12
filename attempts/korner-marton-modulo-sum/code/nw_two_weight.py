"""Two-weight Nair-Wang sum-rate bound (fast float64 version).

Nair-Wang (ISIT 2020, Thm 4 + Remark 3): for every lambda >= 1,
   R_X + lam R_Y >= H(XY) - C_x[H(Y) - lam H(Z)](p_X)      =: cX(lam)
   lam R_X + R_Y >= H(XY) - C_y[H(X) - lam H(Z)](p_Y)      =: cY(lam)
Adding (mu-1)/(lam mu-1) times the first (weight lam) and (lam-1)/(lam mu-1) times the second
(weight mu) gives R_X + R_Y >= L(lam, mu) := [(mu-1) cX(lam) + (lam-1) cY(mu)] / (lam mu - 1).
lam = mu = 1 is the bound max(cX(1), cY(1)) used in earlier attempts; mu -> infinity recovers the
cut-set R_X >= H(X|Y) combined with the X-side bound.  By 2-D LP duality, sup over (lam, mu) of L
together with these limits equals the minimum sum-rate over the whole NW + cut-set polygon.

C[f](x0) = min_s max_u [f(u) - s (u - x0)]  (concave envelope = inf of supporting lines),
computed on a u-grid by golden-section search in s.  Grid => C slightly UNDER-estimated, so the
float bound can only over-state L by the grid error; certify_two_weight.py makes it rigorous.
"""
import sys
import numpy as np
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from km_bounds import basic, hvec, nw, kw_m

U = np.linspace(0.0, 1.0, 20001)


def chan(T):
    T = np.asarray(T, float); px = T.sum(1)
    return px[0], T[0, 0] / px[0], T[1, 1] / px[1]


def fvals(T, lam):
    x0, c, d = chan(T)
    return hvec(U * c + (1 - U) * (1 - d)) - lam * hvec(U * c + (1 - U) * d), x0


def env(T, lam, return_slope=False):
    f, x0 = fvals(T, lam)
    du = U - x0
    g = lambda s: np.max(f - s * du)
    lo, hi = -60.0, 60.0
    r = (np.sqrt(5) - 1) / 2
    a, b = hi - r * (hi - lo), lo + r * (hi - lo)
    ga, gb = g(a), g(b)
    for _ in range(90):
        if ga < gb:
            hi, b, gb = b, a, ga; a = hi - r * (hi - lo); ga = g(a)
        else:
            lo, a, ga = a, b, gb; b = lo + r * (hi - lo); gb = g(b)
    s = (lo + hi) / 2
    return (g(s), s) if return_slope else g(s)


def cX(T, lam):
    return basic(T)["Hxy"] - env(T, lam)


def cY(T, lam):
    return basic(T)["Hxy"] - env(np.asarray(T).T, lam)


def L(T, lam, mu):
    if lam == 1 and mu == 1:
        return max(cX(T, 1), cY(T, 1))
    return ((mu - 1) * cX(T, lam) + (lam - 1) * cY(T, mu)) / (lam * mu - 1)


GRID = np.concatenate([np.linspace(1, 4, 61), np.linspace(4.25, 20, 64), [30, 50, 100, 300]])


def two_weight(T):
    """sup over the grid of L(lam, mu), plus the cut-set limits; returns (value, lam, mu)."""
    T = np.asarray(T, float); b = basic(T)
    HXgY, HYgX = b["Hxy"] - b["Hy"], b["Hxy"] - b["Hx"]
    cx = np.array([cX(T, l) for l in GRID]); cy = np.array([cY(T, l) for l in GRID])
    best = (max(cx[0], cy[0], b["CS"]), 1.0, 1.0)
    for i, l in enumerate(GRID):
        # mu = infinity: R_X >= H(X|Y) combined with X-side weight l
        v = cx[i] / l + (1 - 1 / l) * HXgY
        if v > best[0]: best = (v, l, np.inf)
        v = cy[i] / l + (1 - 1 / l) * HYgX
        if v > best[0]: best = (v, np.inf, l)
        for j, m in enumerate(GRID):
            if l * m == 1: continue
            v = ((m - 1) * cx[i] + (l - 1) * cy[j]) / (l * m - 1)
            if v > best[0]: best = (v, l, m)
    return best


def refine(T, lam, mu, steps=60):
    """Local coordinate refinement of (lam, mu) around a grid optimum."""
    best = L(T, lam, mu); h = 0.25
    for _ in range(steps):
        moved = False
        for dl, dm in ((h, 0), (-h, 0), (0, h), (0, -h)):
            l2, m2 = max(1.0, lam + dl), max(1.0, mu + dm)
            if l2 * m2 == 1: continue
            v = L(T, l2, m2)
            if v > best + 1e-14:
                best, lam, mu, moved = v, l2, m2, True
        if not moved:
            h /= 2
    return best, lam, mu


SOURCES = {"P0": (1, 95, 60, 44), "P1": (22385, 34262, 43328, 25), "G1": (23, 38, 38, 1),
           "G2": (2, 38, 38, 22), "F": (2251, 3931, 3818, 1)}

if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--scan":
        n = int(sys.argv[2]); rng = np.random.default_rng(int(sys.argv[3]) if len(sys.argv) > 3 else 0)
        rows = []
        for k in range(n):
            t = rng.dirichlet([1, 1, 1, 1]); T = t.reshape(2, 2); b = basic(T)
            old = max(b["CS"], cX(T, 1), cY(T, 1))
            new = max(old, two_weight(T)[0])
            inner = min(b["SW"], b["KM"], min(kw_m(T, m) for m in range(2, 13)))
            rows.append((t, old, new, inner))
        out = [(r[3] - r[1], r[3] - r[2], r[2] - r[1]) for r in rows if r[3] - r[1] > 1e-9]
        a = np.array(out)
        print(f"{len(out)}/{n} sources with old gap > 1e-9")
        print("old gap: median %.4f max %.4f" % (np.median(a[:, 0]), a[:, 0].max()))
        print("new gap: median %.4f max %.4f" % (np.median(a[:, 1]), a[:, 1].max()))
        print("improvement: median %.4f max %.4f, frac>1e-3 %.3f" % (np.median(a[:, 2]), a[:, 2].max(), (a[:, 2] > 1e-3).mean()))
        i = int(np.argmax(a[:, 1])); print("worst new-gap source", [r for r in rows if r[3] - r[1] > 1e-9][i][0].round(4))
    else:
        for name, t in SOURCES.items():
            t = np.array(t, float); t /= t.sum(); T = t.reshape(2, 2); b = basic(T)
            v, l, m = two_weight(T)
            if np.isfinite(l) and np.isfinite(m):
                v, l, m = refine(T, l, m)
            old = max(b["CS"], cX(T, 1), cY(T, 1))
            inner = min(b["SW"], b["KM"], min(kw_m(T, k) for k in range(2, 13)))
            print(f"{name} t={t.round(5)} CS={b['CS']:.6f} NW1={old:.6f} two-weight={v:.6f} (lam={l:.4f}, mu={m:.4f})"
                  f" gain={v-old:+.6f} inner(KW)={inner:.6f} gap {inner-old:.4f} -> {inner-v:.4f}")
