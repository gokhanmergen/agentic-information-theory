"""Exhaustive m-letter Ahlswede-Han search over ALL pairs of linear descriptions.

U = A X^m, V = B Y^m with A, B arbitrary binary matrices (only their row spaces
matter).  Per-letter AH sum-rate:
    S_m(A,B) = (1/m) [ H(U,V) + 2 H(Z^m | U,V) ] = (1/m) [ 2 H(Z^m,U,V) - H(U,V) ].
Enumerates every subspace of F_2^m (row-reduced echelon bases) and every pair,
up to simultaneous coordinate permutation of (A,B) (the source is i.i.d.).

Usage: python3 linear_ah_search.py            (fixed test sources, m = 1..5)
       python3 linear_ah_search.py --random N (N Dirichlet(1,1,1,1) sources, m<=4)
Floating point (numpy float64); not an interval-certified computation.
"""
import itertools
import sys
import numpy as np

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from km_bounds import basic, kw_m  # noqa: E402


def subspaces(m):
    """All subspaces of F_2^m as frozensets of their elements (ints)."""
    seen = set()
    out = []
    # grow by spans of subsets of vectors; m <= 6 is small enough
    frontier = [frozenset([0])]
    seen.add(frontier[0])
    out.append(frontier[0])
    while frontier:
        nxt = []
        for S in frontier:
            for v in range(1, 1 << m):
                if v in S:
                    continue
                T = frozenset(S | {s ^ v for s in S})
                if T not in seen:
                    seen.add(T)
                    out.append(T)
                    nxt.append(T)
        frontier = nxt
    return out


def coset_labels(K, m):
    """Label map x -> coset of kernel K (the description is the quotient by K).
    A description with row space W has kernel W^perp; enumerating all kernels
    enumerates all row spaces."""
    lab = -np.ones(1 << m, dtype=np.int64)
    c = 0
    for x in range(1 << m):
        if lab[x] < 0:
            for k in K:
                lab[x ^ k] = c
            c += 1
    return lab, c


def joint_pmf(T, m):
    """p[x, y] for x, y in {0..2^m-1}, i.i.d. letters with law T[x_i][y_i]."""
    T = np.asarray(T, float)
    n = 1 << m
    p = np.ones((n, n))
    xs = np.arange(n)
    for i in range(m):
        xi = (xs >> i) & 1
        p *= T[xi[:, None], xi[None, :]]
    return p


def Hcounts(w):
    w = w[w > 0]
    return float(-(w * np.log2(w)).sum())


def search(T, m, perm_reduce=True):
    n = 1 << m
    p = joint_pmf(T, m).ravel()
    X = np.repeat(np.arange(n), n)
    Y = np.tile(np.arange(n), n)
    Z = X ^ Y
    subs = subspaces(m)
    labs = [coset_labels(K, m) for K in subs]
    best = (np.inf, None)
    results = []
    for i, (la, ca) in enumerate(labs):
        U = la[X]
        for j, (lb, cb) in enumerate(labs):
            V = lb[Y]
            uv = U * cb + V
            huv = Hcounts(np.bincount(uv, weights=p))
            hzuv = Hcounts(np.bincount(uv * n + Z, weights=p))
            s = (2 * hzuv - huv) / m
            results.append((s, i, j))
            if s < best[0] - 1e-13:
                best = (s, (i, j))
    return best, subs, results


def describe(K, m):
    """Row space of the description = K^perp; print a basis of it."""
    W = [w for w in range(1 << m) if all(bin(w & k).count("1") % 2 == 0 for k in K)]
    basis = []
    span = {0}
    for w in W:
        if w not in span:
            basis.append(w)
            span = span | {s ^ w for s in span}
    return [format(b, f"0{m}b")[::-1] for b in basis]


SOURCES = {
    "P0=(1,95,60,44)/200": [[1 / 200, 95 / 200], [60 / 200, 44 / 200]],
    "gapA=(.23,.38,.38,.01)": [[0.23, 0.38], [0.38, 0.01]],
    "gapB=(.02,.38,.38,.22)": [[0.02, 0.38], [0.38, 0.22]],
}


def main_fixed(mmax=5):
    for name, T in SOURCES.items():
        b = basic(T)
        print(f"\n== {name}: SW={b['SW']:.6f} KM={b['KM']:.6f}")
        for m in range(2, mmax + 1):
            (s, (i, j)), subs, res = search(T, m)
            kw = kw_m(T, m)
            print(f"  m={m}: best linear AH = {s:.7f}   KW_m = {kw:.7f}   "
                  f"diff(best-KW) = {s - kw:+.2e}   #pairs={len(res)}")
            print(f"        A rows {describe(subs[i], m)}  B rows {describe(subs[j], m)}")


def main_random(N, mmax=4, seed=1):
    rng = np.random.default_rng(seed)
    stats = {m: [0, 0] for m in range(2, mmax + 1)}
    for _ in range(N):
        t = rng.dirichlet([1, 1, 1, 1])
        T = [[t[0], t[1]], [t[2], t[3]]]
        b = basic(T)
        base = min(b["SW"], b["KM"])
        for m in range(2, mmax + 1):
            (s, _), _, _ = search(T, m)
            kwbest = min(kw_m(T, k) for k in range(2, m + 1))
            if s < kwbest - 1e-9 and s < base - 1e-9:
                stats[m][0] += 1
                print(f"  linear beats KW and min(SW,KM): m={m} t={np.round(t,4)} "
                      f"lin={s:.6f} KW<=m={kwbest:.6f} min(SW,KM)={base:.6f}")
            if s < base - 1e-9:
                stats[m][1] += 1
    for m, (a, c) in stats.items():
        print(f"m={m}: linear beats min(SW,KM) on {c}/{N}; beats KW_(<=m) too on {a}/{N}")


if __name__ == "__main__":
    if len(sys.argv) > 2 and sys.argv[1] == "--random":
        main_random(int(sys.argv[2]))
    else:
        main_fixed(int(sys.argv[1]) if len(sys.argv) > 1 else 5)
