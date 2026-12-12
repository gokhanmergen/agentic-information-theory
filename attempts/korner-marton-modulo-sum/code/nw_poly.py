"""Sum-rate lower bound from the FULL Nair-Wang weighted outer region (all lambda >= 1, both sides)
intersected with the cut-set bounds, versus the lambda = 1 bound used in earlier attempts.
float64 + grid envelopes (not certified).  Usage: python3 nw_poly.py [--scan N]"""
import sys
import numpy as np
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from km_bounds import basic, hvec, upper_hull_at, nw, kw_m
from scipy.optimize import linprog

N = 4001


def env(T, lam, N=N):
    """C_{p(x)}[H(Y) - lam H(Z)] at the true p(x), channel P(Y|X) fixed (grid, lower approx)."""
    T = np.asarray(T, float); px = T.sum(1)
    if px[0] == 0 or px[1] == 0:
        return None
    c = T[0, 0] / px[0]; d = T[1, 1] / px[1]
    xs = np.linspace(0, 1, N)
    f = hvec(xs * c + (1 - xs) * (1 - d)) - lam * hvec(xs * c + (1 - xs) * d)
    return upper_hull_at(xs, f, px[0])


LAMS = np.concatenate([np.linspace(1, 3, 81), np.linspace(3.05, 30, 120), [50, 100, 1000]])


def poly(T, lams=LAMS):
    T = np.asarray(T, float); b = basic(T)
    A = []; bb = []
    for l in lams:
        e = env(T, l)
        if e is not None:
            A.append([-1, -l]); bb.append(-(b['Hxy'] - e))
        e = env(T.T, l)
        if e is not None:
            A.append([-l, -1]); bb.append(-(b['Hxy'] - e))
    A += [[-1, 0], [0, -1], [-1, -1]]
    bb += [-(b['Hxy'] - b['Hy']), -(b['Hxy'] - b['Hx']), -b['Hz']]
    r = linprog([1, 1], A_ub=A, b_ub=bb, bounds=[(None, None)] * 2)
    return r.fun, r.x


def report(t):
    t = np.array(t, float); t /= t.sum(); T = t.reshape(2, 2)
    b = basic(T); p, x = poly(T); n1 = nw(T, 4001)
    inner = min(b['SW'], b['KM'], min(kw_m(T, m) for m in range(2, 9)))
    print(np.round(t, 5), f"CS={b['CS']:.5f} NW1={n1:.5f} poly={p:.5f} at {x.round(4)} inner={inner:.5f} gain={p-max(n1,b['CS']):+.5f}")


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--scan":
        rng = np.random.default_rng(1); n = int(sys.argv[2]); gains = []
        for _ in range(n):
            t = rng.dirichlet([1, 1, 1, 1]); T = t.reshape(2, 2); b = basic(T)
            p, _ = poly(T); n1 = max(nw(T, 4001), b['CS'])
            gains.append((p - n1, tuple(t.round(4))))
        gains.sort()
        g = np.array([a for a, _ in gains])
        print("max gain", gains[-1], "frac>1e-4", (g > 1e-4).mean(), "median", np.median(g))
    else:
        for t in [(1, 95, 60, 44), (22385, 34262, 43328, 25), (23, 38, 38, 1), (2, 38, 38, 22), (2251, 3931, 3818, 0)]:
            report(t)
