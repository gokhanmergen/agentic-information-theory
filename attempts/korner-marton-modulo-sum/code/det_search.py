"""a_m(P) = min over deterministic f:{0,1}^m->*, g:{0,1}^m->* of
   (1/m) [ H(f(X^m), g(Y^m)) + 2 H(Z^m | f(X^m), g(Y^m)) ]
(the m-letter Ahlswede-Han sum-rate with deterministic auxiliaries U=f, V=g).
Exhaustive over all set partitions of {0,1}^m (Bell(2^m) each side): m=2 -> 15x15.
Also returns the minimizing partitions."""
import itertools, numpy as np
from km_bounds import H

def partitions(n):
    # restricted growth strings
    def rec(i, cur, mx):
        if i == n:
            yield tuple(cur); return
        for k in range(mx + 2):
            cur.append(k); yield from rec(i + 1, cur, max(mx, k)); cur.pop()
    yield from rec(0, [], -1)

def a_m(T, m):
    seqs = list(itertools.product((0, 1), repeat=m))
    N = len(seqs)
    idx = {s: i for i, s in enumerate(seqs)}
    P = np.zeros((N, N)); Zi = np.zeros((N, N), dtype=int)
    for i, x in enumerate(seqs):
        for j, y in enumerate(seqs):
            P[i, j] = np.prod([T[a][b] for a, b in zip(x, y)])
            Zi[i, j] = idx[tuple(a ^ b for a, b in zip(x, y))]
    parts = list(partitions(N))
    best = (np.inf, None)
    for f in parts:
        for g in parts:
            nf, ng = max(f) + 1, max(g) + 1
            puv = np.zeros((nf, ng)); puvz = np.zeros((nf, ng, N))
            for i in range(N):
                for j in range(N):
                    puv[f[i], g[j]] += P[i, j]; puvz[f[i], g[j], Zi[i, j]] += P[i, j]
            Huv = H(puv); val = (Huv + 2 * (H(puvz) - Huv)) / m
            if val < best[0] - 1e-15:
                best = (val, (f, g))
    return best

if __name__ == "__main__":
    import sys
    from km_bounds import basic, kw_m
    rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
    for _ in range(int(sys.argv[2]) if len(sys.argv) > 2 else 5):
        T = rng.dirichlet(np.ones(4)).reshape(2, 2)
        b = basic(T); v, fg = a_m(T, 2)
        print(np.round(T.ravel(), 3), "SW %.4f KM %.4f KW2 %.4f a2 %.4f" % (b["SW"], b["KM"], kw_m(T, 2), v), fg)
