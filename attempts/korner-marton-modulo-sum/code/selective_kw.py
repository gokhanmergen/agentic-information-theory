"""'Selective KW' m-letter Ahlswede-Han family: f_S merges x with its complement
x^c = x xor 1^m exactly for the complementary pairs in S, all other words are
singletons.  S = all pairs is Kakishima-Watanabe; S = {} is Slepian-Wolf.
Searches all (S_A, S_B) pairs (2^(2^(m-1)) each side).  float64.
Usage: python3 selective_kw.py m t00 t01 t10 t11"""
import sys
import itertools
import numpy as np
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from km_bounds import basic, kw_m
from linear_ah_search import joint_pmf, Hcounts


def labels(m, S):
    n = 1 << m; full = n - 1
    lab = np.arange(n)
    for x in range(n // 2):           # pair index x <-> {x, x^full} with x < n/2 (x_m = 0)
        if S >> x & 1:
            lab[x ^ full] = x
    return lab


def run(m, t):
    T = [[t[0], t[1]], [t[2], t[3]]]
    n = 1 << m
    p = joint_pmf(T, m).ravel()
    X = np.repeat(np.arange(n), n); Y = np.tile(np.arange(n), n); Z = X ^ Y
    Ls = [labels(m, S) for S in range(1 << (n // 2))]
    best = (np.inf, None)
    for a, la in enumerate(Ls):
        U = la[X]
        for b_, lb in enumerate(Ls):
            uv = U * n + lb[Y]
            s = (2 * Hcounts(np.bincount(uv * n + Z, weights=p)) - Hcounts(np.bincount(uv, weights=p))) / m
            if s < best[0]:
                best = (s, (a, b_))
    s, (a, b_) = best
    words = lambda S: [format(x, f"0{m}b")[::-1] + "~" + format(x ^ (n - 1), f"0{m}b")[::-1]
                       for x in range(n // 2) if S >> x & 1]
    b = basic(T)
    print(f"m={m} t={t}: best selective-KW = {s:.7f} (SW={b['SW']:.6f} KM={b['KM']:.6f} KW_m={kw_m(T, m):.6f})")
    print(f"   merged pairs A: {words(a)}\n   merged pairs B: {words(b_)}")


if __name__ == "__main__":
    run(int(sys.argv[1]), [float(v) for v in sys.argv[2:6]])
