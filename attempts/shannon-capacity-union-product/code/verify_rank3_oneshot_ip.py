#!/usr/bin/env python3
"""Rank-three one-shot extremal problem R_q(k) (attempt 2026-12-08-claude-opus-5-5).

R_q(k) = max sum(w) over integer weights w >= 0 on the antiflags of PG(2,q) with
w(I) <= k for every independent set I of the mutual-incidence graph F_{3,q}.
It equals max alpha(G x H) over graphs G with a rank-<=3 fitting matrix over F_q
and graphs H with alpha(H) <= k (see the attempt file).

Modes
  (default)      exact integer check of the explicit witnesses for q = 2, k = 5, 6, 7:
                 builds H = F_{3,2}[S], checks alpha(H) = k by brute force, checks that
                 the diagonal code is independent in A_{3,2} x H, and checks the rank-3
                 fitting matrix of A_{3,2} over F_2 and alpha(A_{3,2}) = 3.
  --milp         recomputes R_2(k) for k = 1..8, 10, 12 with scipy's HiGHS MILP over all
                 904 maximal independent sets of F_{3,2} (floating-point solver; upper
                 values are solver-certified, not exact-arithmetic certified).
  --localsearch  short clique local search in the OR product F_{r,2} v F_{s,3}
                 (= independent sets of A_{r,2} x A_{s,3}); heuristic only.
Usage: python3 verify_rank3_oneshot_ip.py [--milp] [--localsearch]
"""
import itertools
import sys

import numpy as np


def proj_points(r, q):
    """Normalized representatives (first nonzero = 1) of PG(r-1, q), q prime."""
    return [v for v in itertools.product(range(q), repeat=r)
            if any(v) and next(x for x in v if x) == 1]


def antiflags(r, q):
    """Antiflags (point, hyperplane normal) and the mutual-incidence graph F_{r,q}."""
    P = proj_points(r, q)
    dot = lambda a, b: sum(x * y for x, y in zip(a, b)) % q
    AF = [(x, h) for x in P for h in P if dot(x, h) != 0]
    n = len(AF)
    F = np.zeros((n, n), dtype=bool)
    for i, (x1, h1) in enumerate(AF):
        for j, (x2, h2) in enumerate(AF):
            if i != j and dot(x1, h2) == 0 and dot(x2, h1) == 0:
                F[i, j] = True
    return AF, F


def alpha_bruteforce(adj):
    """Exact independence number by exhaustive branching (small graphs)."""
    n = len(adj)
    nbr = [sum(1 << j for j in range(n) if adj[i][j]) for i in range(n)]
    best = 0

    def rec(cand, size):
        nonlocal best
        if cand == 0:
            best = max(best, size)
            return
        if size + bin(cand).count("1") <= best:
            return
        v = (cand & -cand).bit_length() - 1
        rec(cand & ~(1 << v) & ~nbr[v], size + 1)
        rec(cand & ~(1 << v), size)

    rec((1 << n) - 1, 0)
    return best


def rank_mod2(rows):
    rows = [int("".join(map(str, r)), 2) for r in rows]
    rank = 0
    while rows:
        piv = max(rows)
        if piv == 0:
            break
        rows.remove(piv)
        top = piv.bit_length() - 1
        rows = [r ^ piv if (r >> top) & 1 else r for r in rows]
        rank += 1
    return rank


# Witness supports (point, hyperplane normal) over F_2, all multiplicities one.
WITNESS = {
    5: [((0,0,1),(0,0,1)), ((0,0,1),(0,1,1)), ((0,0,1),(1,1,1)), ((0,1,0),(0,1,1)),
        ((0,1,0),(1,1,0)), ((0,1,1),(0,0,1)), ((0,1,1),(0,1,0)), ((0,1,1),(1,1,0)),
        ((1,0,0),(1,0,0)), ((1,0,0),(1,1,0)), ((1,0,0),(1,1,1)), ((1,1,0),(0,1,0)),
        ((1,1,0),(0,1,1)), ((1,1,0),(1,0,0)), ((1,1,1),(0,0,1)), ((1,1,1),(1,0,0))],
    6: [((0,0,1),(0,1,1)), ((0,0,1),(1,0,1)), ((0,0,1),(1,1,1)), ((0,1,0),(0,1,0)),
        ((0,1,0),(0,1,1)), ((0,1,0),(1,1,0)), ((0,1,1),(0,0,1)), ((0,1,1),(0,1,0)),
        ((0,1,1),(1,1,0)), ((1,0,0),(1,0,0)), ((1,0,0),(1,0,1)), ((1,0,0),(1,1,1)),
        ((1,0,1),(0,0,1)), ((1,0,1),(1,0,0)), ((1,1,0),(0,1,1)), ((1,1,0),(1,0,1)),
        ((1,1,1),(0,0,1)), ((1,1,1),(0,1,0)), ((1,1,1),(1,0,0))],
    7: [((0,0,1),(0,0,1)), ((0,0,1),(0,1,1)), ((0,0,1),(1,0,1)), ((0,0,1),(1,1,1)),
        ((0,1,0),(0,1,0)), ((0,1,0),(1,1,0)), ((0,1,0),(1,1,1)), ((0,1,1),(0,0,1)),
        ((0,1,1),(1,0,1)), ((0,1,1),(1,1,0)), ((1,0,0),(1,0,0)), ((1,0,0),(1,1,0)),
        ((1,0,0),(1,1,1)), ((1,0,1),(0,0,1)), ((1,0,1),(0,1,1)), ((1,0,1),(1,1,0)),
        ((1,1,0),(0,1,0)), ((1,1,0),(0,1,1)), ((1,1,0),(1,0,0)), ((1,1,0),(1,0,1)),
        ((1,1,1),(0,1,0)), ((1,1,1),(1,0,0)), ((1,1,1),(1,1,1))],
}


def exact_checks():
    AF, F = antiflags(3, 2)
    n = len(AF)
    assert n == 28 and all(F.sum(1) == 6)
    A = ~F
    np.fill_diagonal(A, False)          # A_{3,2} = complement of F_{3,2}
    # rank-3 fitting matrix M[(x,h),(y,g)] = x.g over F_2: nonzero diagonal, zero on
    # distinct non-adjacent pairs of A (= mutually incident pairs).
    M = [[sum(a * b for a, b in zip(x, g)) % 2 for (y, g) in AF] for (x, h) in AF]
    assert all(M[i][i] == 1 for i in range(n))
    assert all(M[i][j] == 0 for i in range(n) for j in range(n) if F[i, j])
    assert rank_mod2(M) == 3
    assert alpha_bruteforce(A.tolist()) == 3
    print("A_{3,2}: 28 vertices, F_2 fitting rank 3, alpha = 3, so Theta(A_{3,2}) = 3")
    idx = {v: i for i, v in enumerate(AF)}
    for k, S in WITNESS.items():
        S = [idx[v] for v in S]
        H = F[np.ix_(S, S)]
        aH = alpha_bruteforce(H.tolist())
        # diagonal code {(S_i, i)} in A_{3,2} x H: every pair distinguishable
        for i, j in itertools.combinations(range(len(S)), 2):
            u, v = S[i], S[j]
            g_dist = u != v and not A[u, v]
            h_dist = not H[i, j]
            assert g_dist or h_dist
        print(f"k={k}: |H|={len(S)}, alpha(H)={aH}, independent diagonal code of size "
              f"{len(S)} in A_(3,2) x H  ({len(S)} > 3*alpha(H) = {3 * aH}: "
              f"{len(S) > 3 * aH})")
        assert aH == k


def milp_values():
    import networkx as nx
    from scipy.optimize import Bounds, LinearConstraint, milp
    AF, F = antiflags(3, 2)
    n = len(AF)
    MIS = list(nx.find_cliques(nx.complement(nx.from_numpy_array(F.astype(int)))))
    A = np.zeros((len(MIS), n))
    for i, I in enumerate(MIS):
        A[i, I] = 1
    print("maximal independent sets of F_{3,2}:", len(MIS))
    for k in [1, 2, 3, 4, 5, 6, 7, 8, 10, 12]:
        r = milp(-np.ones(n), constraints=LinearConstraint(A, -np.inf, k),
                 integrality=np.ones(n), bounds=Bounds(0, k))
        lp = milp(-np.ones(n), constraints=LinearConstraint(A, -np.inf, k),
                  bounds=Bounds(0, k))
        print(f"k={k}: R_2(k) = {int(round(-r.fun))}  (LP = {-lp.fun:.3f} = 3.5k)")


def local_search(r1, q1, r2, q2, iters, seed):
    _, X = antiflags(r1, q1)
    _, Y = antiflags(r2, q2)
    Xb, Yb = (~X).astype(np.int16), (~Y).astype(np.int16)
    rng = np.random.default_rng(seed)
    K, best = [], 0
    miss = np.zeros((len(X), len(Y)), np.int16)
    tabu = np.zeros_like(miss, dtype=np.int64)
    for it in range(iters):
        free = np.argwhere((miss == 0) & (tabu <= it))
        if len(free):
            v = tuple(free[rng.integers(len(free))])
            K.append(v); miss += np.outer(Xb[v[0]], Yb[v[1]]).astype(np.int16)
        else:
            one = np.argwhere((miss == 1) & (tabu <= it))
            if len(one) == 0 or rng.uniform() < 0.02:
                u = K[rng.integers(len(K))]
            else:
                v = tuple(one[rng.integers(len(one))])
                u = next(w for w in K if Xb[w[0], v[0]] and Yb[w[1], v[1]])
            K.remove(u); miss -= np.outer(Xb[u[0]], Yb[u[1]]).astype(np.int16)
            tabu[u] = it + 7
        best = max(best, len(K))
    return best


if __name__ == "__main__":
    exact_checks()
    if "--milp" in sys.argv:
        milp_values()
    if "--localsearch" in sys.argv:
        for (r1, r2) in [(3, 4), (4, 3), (4, 4)]:
            print(f"local search alpha(A_({r1},2) x A_({r2},3)) >= "
                  f"{local_search(r1, 2, r2, 3, 4000, 0)}  (product value {r1 * r2})")
