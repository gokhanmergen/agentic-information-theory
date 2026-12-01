"""Exact lower bounds from the second power: t(D^2) and the symmetric clique number of D^2.

Usage: python3 kov_power_lower.py BOUNDS.json          (classes with lo = 2 < up)

D^k is the digraph on V^k with x -> y iff (x_i, y_i) in E for some i (so Sperner codes of
(D^k)^m are exactly Sperner codes of D^{km} and C(D^k) = C(D)^k).
  t(D^2)  = longest sequence x^1, ..., x^m in V^2 with x^a -> x^b for all a < b.
            D^2 contains a transitive tournament on t(D^2) vertices, so C(D) >= sqrt(t(D^2)).
  w(D^2)  = largest Sperner code of length 2 (symmetric clique), C(D) >= sqrt(w(D^2)).
Exact, by memoised recursion over vertex bitmasks.
"""
import itertools, json, sys
from functools import lru_cache


def pairs(n):
    return [(u, v) for u in range(n) for v in range(n) if u != v]


def power(n, E, k):
    V = list(itertools.product(range(n), repeat=k))
    arc = [[any((x[i], y[i]) in E for i in range(k)) for y in V] for x in V]
    return V, arc


def longest_transitive(V, arc):
    N = len(V)
    out = [sum(1 << j for j in range(N) if j != i and arc[i][j]) for i in range(N)]

    @lru_cache(maxsize=None)
    def f(S):
        best, chain = 0, ()
        T = S
        while T:
            i = (T & -T).bit_length() - 1
            T &= T - 1
            l, c = f(S & out[i])
            if l + 1 > best:
                best, chain = l + 1, (i,) + c
        return best, chain

    l, c = f((1 << N) - 1)
    return l, [V[i] for i in c]


def sym_clique(V, arc):
    N = len(V)
    nb = [sum(1 << j for j in range(N) if j != i and arc[i][j] and arc[j][i]) for i in range(N)]
    best = [0, 0]

    def bk(R, P, size):
        if P == 0:
            if size > best[0]:
                best[:] = [size, R]
            return
        if size + bin(P).count("1") <= best[0]:
            return
        while P:
            i = (P & -P).bit_length() - 1
            P &= P - 1
            bk(R | 1 << i, P & nb[i], size + 1)
            if size + bin(P).count("1") <= best[0]:
                return

    bk(0, (1 << N) - 1, 0)
    return best[0], [V[i] for i in range(N) if best[1] >> i & 1]


if __name__ == "__main__":
    R = json.load(open(sys.argv[1]))
    for r in R:
        if not (r["up"] > r["lo"] + 1e-9 and abs(r["lo"] - 2) < 1e-9):
            continue
        n = r["n"]
        E = {p for k, p in enumerate(pairs(n)) if r["mask"] >> k & 1}
        V, arc = power(n, E, 2)
        t2, chain = longest_transitive(V, arc)
        w2, cl = sym_clique(V, arc)
        print(r["mask"], "up=%.4f" % r["up"], "t(D^2)=%d" % t2, "w(D^2)=%d" % w2, "chain", chain, flush=True)
