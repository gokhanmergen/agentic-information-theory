"""Fractional directed local chromatic number of the powers D^k of the 8 open digraphs.

Usage: python3 kov_psi_power.py K mask1 mask2 ...   (masks: 5-vertex classes, kov_enumerate order)

C(D)^k = C(D^k) <= psi*_d(D^k) (Korner-Pilotto-Simonyi bound applied to D^k), and also with
D^k reversed. psi*_d(G) = 1 + min max_v sum_{A independent in und(G), A meets N+(v)} x_A over
fractional colourings x (sum_{A ni v} x_A >= 1).  The LP is solved over all independent sets.
"""
import itertools, sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix


def pairs(n):
    return [(u, v) for u in range(n) for v in range(n) if u != v]


def independent_sets(N, adj):
    nb = [sum(1 << j for j in range(N) if adj(i, j)) for i in range(N)]
    out = []

    def rec(S, cand):
        out.append(S)
        while cand:
            i = (cand & -cand).bit_length() - 1
            cand &= cand - 1
            rec(S | 1 << i, cand & ~nb[i])

    rec(0, (1 << N) - 1)
    return out[1:]


def psi_frac(N, arc):
    und = lambda a, b: a != b and (arc[a][b] or arc[b][a])
    ind = independent_sets(N, und)
    m = len(ind)
    A = lil_matrix((2 * N, m + 1))
    b = np.zeros(2 * N)
    outm = [sum(1 << j for j in range(N) if j != i and arc[i][j]) for i in range(N)]
    for k, S in enumerate(ind):
        for v in range(N):
            if S >> v & 1:
                A[v, k] = -1
            if S & outm[v]:
                A[N + v, k] = 1
    b[:N] = -1
    for v in range(N):
        A[N + v, m] = -1
    c = np.zeros(m + 1); c[-1] = 1
    r = linprog(c, A_ub=A.tocsr(), b_ub=b, bounds=[(0, None)] * (m + 1), method="highs")
    assert r.status == 0, r.message
    return 1 + r.fun, m


if __name__ == "__main__":
    k = int(sys.argv[1])
    for mask in map(int, sys.argv[2:]):
        n = 5
        E = {p for kk, p in enumerate(pairs(n)) if mask >> kk & 1}
        V = list(itertools.product(range(n), repeat=k))
        arc = [[any((x[i], y[i]) in E for i in range(k)) for y in V] for x in V]
        arcr = [[arc[j][i] for j in range(len(V))] for i in range(len(V))]
        p1, m = psi_frac(len(V), arc)
        p2, _ = psi_frac(len(V), arcr)
        p = min(p1, p2)
        print(mask, "k=%d #ind=%d psi*(D^k)=%.6f psi*(rev)=%.6f -> C(D) <= %.6f" % (k, m, p1, p2, p ** (1 / k)), flush=True)
