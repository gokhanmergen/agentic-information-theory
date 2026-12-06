"""Exhaustive 2-letter deterministic AH (all 15 x 15 partition pairs) vs min(SW, KM, KW_2).
Reports every source where some pair beats the KW-block value by > 1e-10.
Usage: python3 det2_vs_kw.py N seed   (N Dirichlet(1,1,1,1) sources)  -- float64."""
import sys
import numpy as np
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from km_bounds import basic, kw_m
from linear_ah_search import joint_pmf, Hcounts


def parts(n):
    out = []
    def rec(p, mx):
        if len(p) == n:
            out.append(p); return
        for c in range(mx + 2):
            rec(p + [c], max(mx, c))
    rec([0], 0)
    return np.array(out)


P = parts(4)
X = np.repeat(np.arange(4), 4); Y = np.tile(np.arange(4), 4); Z = X ^ Y


def best2(T):
    p = joint_pmf(T, 2).ravel()
    best = (np.inf, None)
    for i, f in enumerate(P):
        for j, g in enumerate(P):
            uv = f[X] * 4 + g[Y]
            s = (2 * Hcounts(np.bincount(uv * 4 + Z, weights=p)) - Hcounts(np.bincount(uv, weights=p))) / 2
            if s < best[0]:
                best = (s, (i, j))
    return best


if __name__ == "__main__":
    N, seed = int(sys.argv[1]), int(sys.argv[2])
    rng = np.random.default_rng(seed)
    bad = 0
    for _ in range(N):
        t = rng.dirichlet([1, 1, 1, 1]); T = [[t[0], t[1]], [t[2], t[3]]]
        b = basic(T); ref = min(b["SW"], b["KM"], kw_m(T, 2))
        s, (i, j) = best2(T)
        if s < ref - 1e-10:
            bad += 1
            print("BEATS KW-block value:", np.round(t, 5), s, ref, P[i], P[j])
    print(f"{bad}/{N} sources where a 2-letter deterministic pair beats min(SW,KM,KW2)")
