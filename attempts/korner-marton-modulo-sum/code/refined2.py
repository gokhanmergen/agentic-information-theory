"""The 2-letter 'merge-one-complementary-pair' Ahlswede-Han code.
U = f(X1,X2), V = f(Y1,Y2) with f's cells {00,11} | {10} | {01}  (and the 3 other
choices of which complementary pair / relabelling, via symmetries of the source).
Compares with SW, KM, KW_k (k<=32), and the outer bounds CS, NW.  float64.
Usage: python3 refined2.py t00 t01 t10 t11 | python3 refined2.py --scan N"""
import sys
import numpy as np
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from km_bounds import basic, kw_m, nw
from linear_ah_search import joint_pmf, Hcounts

X = np.repeat(np.arange(4), 4); Y = np.tile(np.arange(4), 4); Z = X ^ Y
# x encoded as x1 + 2 x2: 0=00, 1=10, 2=01, 3=11
F_MERGE00_11 = np.array([0, 1, 2, 0])      # {00,11},{10},{01}
F_MERGE10_01 = np.array([0, 1, 1, 2])      # {00},{10,01},{11}
F_KW = np.array([0, 1, 1, 0])


def S2(T, f, g):
    p = joint_pmf(T, 2).ravel()
    uv = f[X] * 4 + g[Y]
    return (2 * Hcounts(np.bincount(uv * 4 + Z, weights=p)) - Hcounts(np.bincount(uv, weights=p))) / 2


def refined(T):
    return min(S2(T, f, g) for f in (F_MERGE00_11, F_MERGE10_01) for g in (F_MERGE00_11, F_MERGE10_01))


def table(t):
    T = [[t[0], t[1]], [t[2], t[3]]]
    b = basic(T)
    kws = {k: kw_m(T, k) for k in range(2, 33)}
    kb = min(kws, key=kws.get)
    r = refined(T)
    print(f"t={t}\n SW={b['SW']:.7f} KM={b['KM']:.7f} best KW_k (k<=32) = KW_{kb} = {kws[kb]:.7f}")
    print(f" refined 2-letter = {r:.7f}   improvement over min(SW,KM,KW) = {min(b['SW'], b['KM'], kws[kb]) - r:+.6f}")
    print(f" outer: CS={b['CS']:.7f} NW={nw(T):.7f}")


if __name__ == "__main__":
    if sys.argv[1] == "--scan":
        rng = np.random.default_rng(3); N = int(sys.argv[2]); c = 0; best = (0, None)
        for _ in range(N):
            t = rng.dirichlet([1, 1, 1, 1]); T = [[t[0], t[1]], [t[2], t[3]]]
            b = basic(T)
            base = min(b["SW"], b["KM"], min(kw_m(T, k) for k in range(2, 9)))
            d = base - refined(T)
            if d > 1e-10:
                c += 1
                if d > best[0]:
                    best = (d, t)
        print(f"refined beats min(SW,KM,KW_2..8) on {c}/{N}; largest margin {best[0]:.5f} at {np.round(best[1], 5)}")
    else:
        table([float(a) for a in sys.argv[1:5]])
