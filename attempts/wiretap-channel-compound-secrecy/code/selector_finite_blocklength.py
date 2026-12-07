"""Finite-blocklength n-letter secrecy values A_n for the two-bit selector channel.

Channel: input x=(x0,x1) in {0,1}^2; Bob sees (J, x_J) with fresh fair J;
Eve in fixed state s sees x_s.  A_n = sup_{P_{V X^n}} [I(V;Y^n) - max_s I(V;Z_s^n)].

This script
 (1) evaluates the proved upper bound  U_n = E min(B, n-B),  B ~ Bin(n,1/2);
 (2) evaluates the share-scheme lower bound for an explicit binary matrix G
     (V, K uniform on GF(2)^k, a = G K, b = G (K+V)):
         L_n(G) = 2^-n sum_A [rank G_{A^c} + rank G_A] - rank G ;
     maximized exhaustively over G for small n, and the random-G average;
 (3) evaluates general binary linear schemes by random search
     (x-coordinates are linear forms in (V,R));
 (4) optionally solves the Shannon-type LP outer bound for small n (scipy HiGHS).
All rank/LP computations are exact (GF(2)) or floating LP; the LP only gives
numerical evidence, not a proof.
Usage: python3 selector_finite_blocklength.py [--lp N]
"""
from fractions import Fraction as F
from itertools import product, combinations
from math import comb
import random, sys


def rank_gf2(rows):
    rows = [r for r in rows]
    rank = 0
    while rows:
        pivot = rows.pop()
        if pivot == 0:
            continue
        rank += 1
        low = pivot & -pivot
        rows = [r ^ pivot if r & low else r for r in rows]
    return rank


def upper(n):
    return F(sum(comb(n, b) * min(b, n - b) for b in range(n + 1)), 2 ** n)


def share_value(G, n):
    """G: list of n row bitmasks over GF(2)^k."""
    tot = 0
    for A in range(2 ** n):
        rA = rank_gf2([G[i] for i in range(n) if A >> i & 1])
        rC = rank_gf2([G[i] for i in range(n) if not A >> i & 1])
        tot += rA + rC
    return F(tot, 2 ** n) - rank_gf2(G)


def best_share(n, kmax=None):
    best = (F(0), None)
    for k in range(1, (kmax or n) + 1):
        for G in product(range(1, 2 ** k), repeat=n):
            if list(G) != sorted(G):
                continue  # row order irrelevant
            v = share_value(list(G), n)
            if v > best[0]:
                best = (v, (k, G))
    return best


def random_share_avg(n, k, trials=2000, seed=1):
    rnd = random.Random(seed)
    s = F(0)
    for _ in range(trials):
        G = [rnd.randrange(2 ** k) for _ in range(n)]
        s += share_value(G, n)
    return s / trials


def general_linear(n, k, r, trials, seed=2):
    """x_{i,c} = <m_{i,c}, (V,R)>; objective E_T[I(V;X_T)] - max(I(V;a),I(V;b))."""
    rnd = random.Random(seed)
    maskR = (1 << r) - 1  # low r bits = R part, high k bits = V part
    def info(forms):
        return rank_gf2(forms) - rank_gf2([f & maskR for f in forms])
    best = (F(-1), None)
    for _ in range(trials):
        M = [[rnd.randrange(2 ** (k + r)) for _ in range(2)] for _ in range(n)]
        a = [M[i][0] for i in range(n)]; b = [M[i][1] for i in range(n)]
        t = max(info(a), info(b))
        tot = sum(info([M[i][A >> i & 1] for i in range(n)]) for A in range(2 ** n))
        v = F(tot, 2 ** n) - t
        if v > best[0]:
            best = (v, M)
    return best


def shannon_lp(n):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import lil_matrix
    N = 2 * n + 1  # var 0 = V, 1..n = a_i, n+1..2n = b_i
    full = (1 << N) - 1
    nv = 1 << N  # H(S) for S subset, index S (H(empty) fixed 0) ; extra var t
    tvar = nv
    rows, rhs = [], []
    def add(coeffs, b):
        rows.append(coeffs); rhs.append(b)
    # elemental inequalities (as <= 0 constraints)
    for i in range(N):
        rest = full & ~(1 << i)
        add({rest: 1, full: -1}, 0)  # H(full)-H(rest) >= 0
    for i, j in combinations(range(N), 2):
        others = [k for k in range(N) if k not in (i, j)]
        for m in range(1 << len(others)):
            K = 0
            for idx, k in enumerate(others):
                if m >> idx & 1:
                    K |= 1 << k
            # I(i;j|K) >= 0 : H(iK)+H(jK)-H(ijK)-H(K) >= 0
            c = {}
            for S, w in ((K | 1 << i, -1), (K | 1 << j, -1), (K | 1 << i | 1 << j, 1), (K, 1)):
                c[S] = c.get(S, 0) + w
            add(c, 0)
    for i in range(1, N):
        add({1 << i: 1}, 1)  # binary coordinates
    def I_V(S):  # I(V;X_S) = H(V)+H(S)-H(VS)
        return {1: 1, S: 1, S | 1: -1}
    amask = sum(1 << i for i in range(1, n + 1)); bmask = sum(1 << i for i in range(n + 1, 2 * n + 1))
    for S in (amask, bmask):
        c = {k: -v for k, v in I_V(S).items()}  # I(V;S) - t <= 0
        c[tvar] = 1
        c = {k: (v if k != tvar else 0) for k, v in c.items()}
        c2 = {k: -w for k, w in c.items()}
        c2[tvar] = -1
        add(c2, 0)
    obj = {}
    for A in range(2 ** n):
        S = sum(1 << (1 + i + (n if A >> i & 1 else 0)) for i in range(n))
        for k, v in I_V(S).items():
            obj[k] = obj.get(k, 0) + F(v, 2 ** n)
    nvar = nv + 1
    Aub = lil_matrix((len(rows), nvar))
    for r_, c in enumerate(rows):
        for k, v in c.items():
            if k == 0:
                continue
            Aub[r_, k] += v
    cvec = np.zeros(nvar)
    for k, v in obj.items():
        if k:
            cvec[k] -= float(v)
    cvec[tvar] += 1.0
    bounds = [(0, 0)] + [(0, None)] * (nv - 1) + [(None, None)]
    res = linprog(cvec, A_ub=Aub.tocsr(), b_ub=np.array(rhs, dtype=float), bounds=bounds, method="highs")
    return -res.fun, res.status


def expected_rank(m, k):
    """E rank of a uniform random m x k matrix over GF(2) (row-by-row DP, floats)."""
    dist = [1.0] + [0.0] * k
    for _ in range(m):
        new = [0.0] * (k + 1)
        for r, p in enumerate(dist):
            if p == 0.0:
                continue
            up = 1.0 - 2.0 ** (r - k)
            new[r] += p * (1 - up)
            if r < k:
                new[r + 1] += p * up
        dist = new
    return sum(r * p for r, p in enumerate(dist))


def random_share_exact(n, k):
    """E_G L_n(G) for uniform random n x k G (exact up to float rounding)."""
    from math import comb
    er = [expected_rank(m, k) for m in range(n + 1)]
    return sum(comb(n, b) / 2 ** n * (er[b] + er[n - b]) for b in range(n + 1)) - er[n]


def asymptotics_table(ns=(4, 8, 16, 32, 64, 128, 256, 512)):
    import math
    for n in ns:
        U = float(upper(n))
        best = max(random_share_exact(n, k) for k in range(max(1, n // 2 - 2), n // 2 + 3))
        print(f"n={n:4d}: U_n={U:10.4f}  random-share={best:10.4f}  U_n-L_n={U-best:.4f}"
              f"  sqrt(n)*(U_n-L_n)={(U-best)*math.sqrt(n):.3f}  n/2-U_n={n/2-U:.4f}"
              f"  sqrt(n/2pi)={math.sqrt(n/(2*math.pi)):.4f}")


if __name__ == "__main__":
    for n in range(1, 9):
        print(f"n={n}: upper E min(B,n-B) = {upper(n)} = {float(upper(n)):.6f};  n/2 = {n/2}")
    for n in range(1, 6):
        v, w = best_share(n, kmax=3)
        print(f"n={n}: best binary share scheme (k<=3, exhaustive) = {v} = {float(v):.6f} via {w}")
    for n in (8, 10):
        k = n // 2
        print(f"n={n}: random-G share average (k={k}) = {float(random_share_avg(n, k, 300)):.4f}, upper {float(upper(n)):.4f}")
    for n in (4,):
        v, _ = general_linear(n, 2, 3, 20000)
        print(f"n={n}: random general linear (k=2,r=3) best = {v} = {float(v):.6f}")
    for n in range(1, 40):  # closed form E min(B,n-B) = n/2 - ceil(n/2) C(n,ceil(n/2)) / 2^n
        c = (n + 1) // 2
        assert upper(n) == F(n, 2) - F(c * comb(n, c), 2 ** n)
    print("closed form for E min(B,n-B) checked for n < 40")
    asymptotics_table()
    if "--lp" in sys.argv:
        N = int(sys.argv[sys.argv.index("--lp") + 1])
        for n in range(1, N + 1):
            val, st = shannon_lp(n)
            print(f"n={n}: Shannon LP outer bound = {val:.6f} (status {st}); proved upper {float(upper(n)):.6f}")
