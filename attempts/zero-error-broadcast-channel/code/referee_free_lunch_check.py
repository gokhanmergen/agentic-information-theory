"""Independent referee checks for 2026-12-06-claude-opus-5-5-general-no-free-lunch.md
(see 2026-12-06-claude-opus-5-5-referee-free-lunch.md).  Shares no code with free_lunch_census.py.

1. Census (Claim 8) via different characterisations:
     swap at edge e            <=> alpha(G - e) > alpha(G)
     e split by a min clique partition <=> chibar(G - e) == alpha(G)
   alpha and chibar by bitmask brute force / subset DP.
2. Exact PSD of I + A/2 - J/3 for the leftover 7-vertex graph: all 127 principal minors >= 0
   (Fractions).
3. The 9-vertex graph G0 of the referee report: alpha = chibar = 4, no swap in G0 (exact) and
   no swap in G0^{x2} (MILP via scipy/HiGHS: alpha(G0^2 - e) = 16 for all 644 edges).
Run: python3 referee_free_lunch_check.py   (about 10 s; needs networkx, numpy, scipy)
"""
import itertools
from fractions import Fraction

import networkx as nx
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp


def masks(G):
    n = G.number_of_nodes()
    nb = [0] * n
    for u, v in G.edges():
        nb[u] |= 1 << v
        nb[v] |= 1 << u
    return n, nb


def alpha_nb(n, nb):
    best = 0
    for S in range(1 << n):
        c = bin(S).count("1")
        if c <= best:
            continue
        T, ok = S, True
        while T:
            v = (T & -T).bit_length() - 1
            T &= T - 1
            if nb[v] & S:
                ok = False
                break
        if ok:
            best = c
    return best


def chibar_nb(n, nb):
    full = (1 << n) - 1
    isclq = [all(not ((S & ~(1 << v)) & ~nb[v]) for v in range(n) if S >> v & 1)
             for S in range(1 << n)]
    dp = [99] * (1 << n)
    dp[0] = 0
    for S in range(1, 1 << n):
        low = S & -S
        R = S ^ low
        sub = R
        while True:
            C = sub | low
            if isclq[C] and dp[S ^ C] + 1 < dp[S]:
                dp[S] = dp[S ^ C] + 1
            if sub == 0:
                break
            sub = (sub - 1) & R
    return dp[full]


def classify(G):
    n, nb = masks(G)
    a = alpha_nb(n, nb)
    if chibar_nb(n, nb) != a:
        return None
    sw, sp = False, True
    for u, v in G.edges():
        nb2 = nb[:]
        nb2[u] &= ~(1 << v)
        nb2[v] &= ~(1 << u)
        sw |= alpha_nb(n, nb2) > a
        sp &= chibar_nb(n, nb2) == a
    return sw, sp


def census():
    st = dict(graphs_with_edges=0, alpha_eq_chibar=0, swap=0, split=0, both=0, neither=0)
    for G in nx.graph_atlas_g():
        if G.number_of_nodes() == 0 or G.number_of_edges() == 0:
            continue
        st["graphs_with_edges"] += 1
        r = classify(G)
        if r is None:
            continue
        st["alpha_eq_chibar"] += 1
        sw, sp = r
        st["both" if sw and sp else "swap" if sw else "split" if sp else "neither"] += 1
    return st


def det(A):
    A = [r[:] for r in A]
    n, d = len(A), Fraction(1)
    for k in range(n):
        p = next((i for i in range(k, n) if A[i][k] != 0), None)
        if p is None:
            return Fraction(0)
        if p != k:
            A[k], A[p] = A[p], A[k]
            d = -d
        d *= A[k][k]
        for i in range(k + 1, n):
            f = A[i][k] / A[k][k]
            for j in range(k, n):
                A[i][j] -= f * A[k][j]
    return d


def leftover_psd():
    E = [(0, 1), (0, 3), (0, 5), (1, 2), (1, 5), (2, 3), (2, 6), (3, 6), (4, 5), (4, 6)]
    M = [[Fraction(int(i == j)) - Fraction(1, 3) for j in range(7)] for i in range(7)]
    for u, v in E:
        M[u][v] += Fraction(1, 2)
        M[v][u] += Fraction(1, 2)
    return all(det([[M[i][j] for j in S] for i in S]) >= 0
               for k in range(1, 8) for S in itertools.combinations(range(7), k))


G0_EDGES = [(0, 2), (0, 6), (0, 7), (1, 4), (1, 5), (1, 6), (2, 4), (2, 8), (3, 4), (3, 5),
            (3, 7), (4, 7), (5, 7), (6, 8)]


def mis_milp(H):
    ns = list(H.nodes())
    if not ns:
        return 0
    ix = {v: i for i, v in enumerate(ns)}
    rows = []
    for u, v in H.edges():
        r = np.zeros(len(ns))
        r[ix[u]] = r[ix[v]] = 1
        rows.append(r)
    cons = [LinearConstraint(np.array(rows), -np.inf, 1)] if rows else []
    res = milp(-np.ones(len(ns)), constraints=cons, integrality=np.ones(len(ns)),
               bounds=Bounds(0, 1))
    return round(-res.fun)


def g0_checks():
    G = nx.Graph()
    G.add_nodes_from(range(9))
    G.add_edges_from(G0_EDGES)
    n, nb = masks(G)
    a, cb = alpha_nb(n, nb), chibar_nb(n, nb)
    sw, sp = classify(G)
    G2 = nx.strong_product(G, G)
    a2 = mis_milp(G2)
    swaps2 = 0
    for x, y in G2.edges():
        rem = set(G2[x]) | set(G2[y]) | {x, y}
        if mis_milp(G2.subgraph([v for v in G2 if v not in rem])) + 2 > a2:
            swaps2 += 1
    return dict(alpha=a, chibar=cb, swap=sw, split=sp, alpha_G2=a2, edges_G2=G2.number_of_edges(),
                swaps_in_G2=swaps2)


if __name__ == "__main__":
    print("census:", census())
    print("leftover 7-vertex graph: I + A/2 - J/3 PSD (all principal minors >= 0):", leftover_psd())
    print("G0:", g0_checks())
