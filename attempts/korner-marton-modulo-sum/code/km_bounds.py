"""Inner and outer bounds on the minimum sum-rate R*_sum for the Korner-Marton
modulo-two sum problem, binary source P = [[t00, t01], [t10, t11]] (rows x, cols y).

Inner (achievable):
  SW  = H(X,Y)                      (Slepian-Wolf)
  KM  = 2 H(Z)                      (Korner-Marton linear codes)
  KWm = m-letter Ahlswede-Han with U_i = X_i xor X_{i+1}, V_i = Y_i xor Y_{i+1}
        (Kakishima-Watanabe 2022; Tsujino-Watanabe 2026, Lemma 6 type formula)
Outer (converse):
  CS  = max(H(X|Y) + H(Y|X), H(Z))  (cut-set / genie)
  NWx = H(X,Y) - C_x[H(Y) - H(Z)](p_X)   (Nair-Wang ISIT 2020, Thm 1, lambda = 1)
  NWy = H(X,Y) - C_y[H(X) - H(Z)](p_Y)   (same, roles swapped)
  C_x[f] = upper concave envelope in P(X=0) with P(Y|X) fixed.
All logs base 2.  Envelopes are computed on a grid of N points; the grid
envelope is <= the true envelope, so the computed NW value can only
OVER-estimate the true NW bound, by at most the grid interpolation error
(reported by `nw_grid_error`).  Not a certified computation.
"""
import numpy as np
from math import lgamma, log

LOG2 = np.log(2.0)


def H(p):
    p = np.asarray(p, dtype=float).ravel()
    p = p[p > 0]
    return float(-(p * np.log2(p)).sum())


def h(q):
    return H([q, 1 - q])


def hvec(q):
    q = np.clip(np.asarray(q, float), 0.0, 1.0)
    with np.errstate(divide="ignore", invalid="ignore"):
        a = np.where(q > 0, -q * np.log2(np.where(q > 0, q, 1)), 0.0)
        b = np.where(q < 1, -(1 - q) * np.log2(np.where(q < 1, 1 - q, 1)), 0.0)
    return a + b


def basic(T):
    T = np.asarray(T, float)
    Hxy = H(T)
    Hx = H(T.sum(1))
    Hy = H(T.sum(0))
    Hz = H([T[0, 0] + T[1, 1], T[0, 1] + T[1, 0]])
    return dict(SW=Hxy, KM=2 * Hz, Hxy=Hxy, Hx=Hx, Hy=Hy, Hz=Hz,
                CS=max(Hxy - Hy + Hxy - Hx, Hz))


def upper_hull_at(xs, fs, x0):
    """Value at x0 of the upper concave envelope of points (xs, fs), xs sorted."""
    hull = []
    for x, f in zip(xs, fs):
        while len(hull) >= 2:
            (x1, f1), (x2, f2) = hull[-2], hull[-1]
            # remove middle point if it lies on/below the chord
            if (f2 - f1) * (x - x1) <= (f - f1) * (x2 - x1):
                hull.pop()
            else:
                break
        hull.append((x, f))
    hx = np.array([p[0] for p in hull])
    hf = np.array([p[1] for p in hull])
    return float(np.interp(x0, hx, hf))


def nw_one_side(T, N=20001):
    """H(X,Y) - C_x[H(Y)-H(Z)](P(X=0)), channel P(Y|X) held fixed."""
    T = np.asarray(T, float)
    px = T.sum(1)
    if px[0] == 0 or px[1] == 0:
        return basic(T)["SW"]  # X deterministic: U trivial; bound = H(XY)
    c = T[0, 0] / px[0]          # P(Y=0|X=0)
    d = T[1, 1] / px[1]          # P(Y=1|X=1)
    xs = np.linspace(0, 1, N)
    py0 = xs * c + (1 - xs) * (1 - d)
    pz0 = xs * c + (1 - xs) * d
    f = hvec(py0) - hvec(pz0)
    C = upper_hull_at(xs, f, px[0])
    return basic(T)["SW"] - C


def nw(T, N=20001):
    T = np.asarray(T, float)
    return max(nw_one_side(T, N), nw_one_side(T.T, N))


def kw_m(T, m):
    """Exact sum-rate of m-letter AH with adjacent-XOR auxiliaries (per letter).
    R = H(XY) + (1/m) [H(XY|UV) - 2 H(XY|UV Z_m)], computed over joint types."""
    T = np.asarray(T, float)
    if m == 1:
        return basic(T)["KM"]
    t = [T[0, 0], T[0, 1], T[1, 0], T[1, 1]]
    lt = [np.log2(v) if v > 0 else -np.inf for v in t]
    A = 0.0  # H(XY|UV)
    B = 0.0  # H(XY|UV,Z_m)
    for n00 in range(m + 1):
        for n01 in range(m + 1 - n00):
            for n10 in range(m + 1 - n00 - n01):
                n11 = m - n00 - n01 - n10
                ns = (n00, n01, n10, n11)
                def lp(a, b, c_, d_):
                    s = 0.0
                    for k, v in zip((a, b, c_, d_), lt):
                        if k > 0:
                            if v == -np.inf:
                                return -np.inf
                            s += k * v
                    return s
                l0 = lp(n00, n01, n10, n11)          # (x, y)
                if l0 == -np.inf:
                    continue
                l_ybar = lp(n01, n00, n11, n10)      # (x, ybar)
                l_xbar = lp(n10, n11, n00, n01)      # (xbar, y)
                l_both = lp(n11, n10, n01, n00)      # (xbar, ybar)
                logmult = (lgamma(m + 1) - sum(lgamma(k + 1) for k in ns)) / log(2)
                w = 2.0 ** (logmult + l0)            # prob of the type class
                L = np.array([l0, l_ybar, l_xbar, l_both])
                mx = L.max()
                S = mx + np.log2(np.sum(2.0 ** (L - mx)))
                L2 = np.array([l0, l_both])
                mx2 = L2.max()
                S2 = mx2 + np.log2(np.sum(2.0 ** (L2 - mx2)))
                A += w * (S - l0)
                B += w * (S2 - l0)
    return basic(T)["SW"] + (A - 2 * B) / m


def all_bounds(T, ms=(2, 3, 4, 6, 8, 12, 16, 24, 32), N=20001):
    b = basic(T)
    kw = {m: kw_m(T, m) for m in ms}
    best_kw = min(kw.values())
    inner = min(b["SW"], b["KM"], best_kw)
    outer = max(b["CS"], nw(T, N))
    return dict(**b, NW=nw(T, N), KW=kw, inner=inner, outer=outer, gap=inner - outer)


if __name__ == "__main__":
    # sanity: DSBS(0.1): all equal 2h(0.1)
    p = 0.1
    T = np.array([[(1 - p) / 2, p / 2], [p / 2, (1 - p) / 2]])
    r = all_bounds(T, ms=(2, 4))
    print("DSBS", r["SW"], r["KM"], r["CS"], r["NW"], r["KW"])
    # Ahlswede-Han example
    T = np.array([[0.003920, 0.019920], [0.976080, 0.000080]])
    r = all_bounds(T, ms=(2, 4))
    print("AH83", {k: r[k] for k in ("SW", "KM", "CS", "NW")}, r["KW"])
