"""Lower bounds for the 8 open digraphs from "transitive sums of blobs" inside D^2.

Usage: python3 kov_blob_lower.py CLASSES.txt BOUNDS.json mask1 mask2 ...

Lemma (proved in the attempt file): if a digraph G contains disjoint vertex sets B_1..B_m with
(b, b') an arc for all b in B_i, b' in B_j, i < j, then C(G) >= C(G[B_1]) + ... + C(G[B_m]).

We apply it to G = D^2 (C(D^2) = C(D)^2).  A blob is any vertex set of size <= 5 whose induced
digraph is isomorphic to a class with a known lower bound L > t(class) (only irrational
blobs help; singletons have weight 1).  For the open class D itself we use the current lower
bound c on C(D) (valid since C(D) >= c), and iterate c <- sqrt(best(c)) to a fixed point.
best(c) = max total weight of a transitive sum of blobs, computed exactly by memoised search
on vertex bitmasks of D^2.
"""
import itertools, json, sys
from functools import lru_cache
import numpy as np

sys.setrecursionlimit(10000)
SQ5 = 5 ** 0.5


def pairs(n):
    return [(u, v) for u in range(n) for v in range(n) if u != v]


def canon_table(n):
    P = pairs(n)
    idx = {p: k for k, p in enumerate(P)}
    masks = np.arange(1 << len(P), dtype=np.uint32)
    best = masks.copy()
    for perm in itertools.permutations(range(n)):
        img = np.zeros_like(masks)
        for k, (u, v) in enumerate(P):
            img |= ((masks >> np.uint32(k)) & np.uint32(1)) << np.uint32(idx[(perm[u], perm[v])])
        np.minimum(best, img, out=best)
    return best


def main():
    bounds = json.load(open(sys.argv[2]))
    lo = {(r["n"], r["mask"]): r["lo"] for r in bounds}
    tt = {(r["n"], r["mask"]): r["t"] for r in bounds}
    # the 27 classes with t = 2 and C5 / C5+chord underlying graph: t(H^2) = 5 => C >= sqrt5
    # (kov_power_lower.py); recomputed here on the fly would be slow, so pass them in by rule:
    for key, r in [((r["n"], r["mask"]), r) for r in bounds]:
        if r["n"] == 5 and abs(r["lo"] - 2) < 1e-9 and r["up"] > 2 + 1e-9:
            lo[key] = SQ5
    tables = {n: canon_table(n) for n in (3, 4, 5)}
    opens = [int(a) for a in sys.argv[3:]]
    for mask in opens:
        n = 5
        E = {p for k, p in enumerate(pairs(n)) if mask >> k & 1}
        V = list(itertools.product(range(n), repeat=2))
        N = len(V)
        arc = [[i != j and any((V[i][a], V[j][a]) in E for a in range(2)) for j in range(N)] for i in range(N)]
        out = [sum(1 << j for j in range(N) if arc[i][j]) for i in range(N)]
        blobs = []  # (bitmask, key) ; weight looked up later
        for s in (3, 4, 5):
            P = pairs(s)
            for S in itertools.combinations(range(N), s):
                m = sum(1 << k for k, (a, b) in enumerate(P) if arc[S[a]][S[b]])
                key = (s, int(tables[s][m]))
                if lo[key] > tt[key] + 1e-9:
                    bm = sum(1 << i for i in S)
                    co = (1 << N) - 1
                    for i in S:
                        co &= out[i]
                    blobs.append((bm, co, key))
        keys = sorted({b[2] for b in blobs})
        print(mask, "irrational blobs:", len(blobs), "classes:", [(k, round(lo[k], 4)) for k in keys], flush=True)
        c = lo[(5, mask)]
        for it in range(20):
            w = {k: (c if k == (5, mask) else lo[k]) for k in keys}

            @lru_cache(maxsize=None)
            def f(S):
                best = 0.0
                T = S
                while T:  # singletons
                    i = (T & -T).bit_length() - 1
                    T &= T - 1
                    best = max(best, 1 + f(S & out[i]))
                for bm, co, key in blobs:
                    if bm & S == bm:
                        best = max(best, w[key] + f(S & co))
                return best

            val = f((1 << N) - 1)
            newc = val ** 0.5
            print("   iter", it, "c=%.6f  best transitive blob sum in D^2 = %.6f  -> C >= %.6f" % (c, val, newc), flush=True)
            if newc <= c + 1e-12:
                break
            c = newc


main()
