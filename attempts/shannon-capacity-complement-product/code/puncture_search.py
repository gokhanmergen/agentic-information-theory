"""Search induced subgraphs H = G[W] of a parent graph G that carries a low-rank fitting
matrix M over a field F, minimising   rank_F(M[W,W]) * theta(Hbar)   relative to |W|.

Theta(H) <= rank_F(M[W,W])  (principal submatrix of a fitting matrix fits the induced subgraph)
Theta(Hbar) <= theta(Hbar)  (Lovasz)
so  Theta(H) Theta(Hbar) <= rank * theta(Hbar).

Greedy vertex deletion from the full set followed by 1-swap local improvement at each size.
Numerical theta here is only a SCREEN; certified values are produced in certify.py.
"""
import itertools
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cplib import theta, complement  # noqa: E402


def pg2_orthogonality(q):
    """Non-isotropic points of PG(2,q) (q odd prime) for Q(x)=x0^2+x1^2+x2^2;
    adjacency = non-orthogonal.  The Gram matrix (x.y mod q) fits G and has rank 3."""
    pts = []
    for v in itertools.product(range(q), repeat=3):
        nz = [c for c in v if c]
        if nz and nz[0] == 1 and sum(c * c for c in v) % q:
            pts.append(v)
    P = np.array(pts, dtype=np.int64)
    Gram = (P @ P.T) % q
    n = len(P)
    A = ((Gram != 0) & ~np.eye(n, dtype=bool)).astype(np.int64)
    return P, Gram, A


def greedy(Abar, rank_fn, n_min, log=print, swaps=True):
    n = Abar.shape[0]
    W = list(range(n))
    cache = {}

    def th(Wt):
        key = tuple(sorted(Wt))
        if key not in cache:
            cache[key] = theta(Abar[np.ix_(key, key)])
        return cache[key]

    results = {}
    cur = th(W)
    while len(W) > n_min:
        best = None
        for v in W:
            W2 = [w for w in W if w != v]
            val = rank_fn(W2) * th(W2)
            if best is None or val < best[0]:
                best = (val, v)
        W = [w for w in W if w != best[1]]
        # 1-swap improvement
        improved = swaps
        while improved:
            improved = False
            base = rank_fn(W) * th(W)
            outside = [v for v in range(n) if v not in W]
            for a in list(W):
                for b in outside:
                    W2 = [w for w in W if w != a] + [b]
                    val = rank_fn(W2) * th(W2)
                    if val < base - 1e-6:
                        W, base, improved = W2, val, True
                        break
                if improved:
                    break
        val = rank_fn(W) * th(W)
        results[len(W)] = (val, sorted(W))
        log(f"m={len(W):3d} bound={val:.4f} margin m-bound={len(W) - val:+.4f} W={sorted(W)}")
    return results


if __name__ == "__main__":
    q = int(sys.argv[1])
    n_min = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    P, Gram, A = pg2_orthogonality(q)
    Abar = complement(A)
    print(f"PG(2,{q}) non-isotropic points: n={len(P)}")
    swaps = (len(sys.argv) <= 3 or sys.argv[3] != "noswap")
    greedy(Abar, lambda W: 3, n_min, log=lambda s: print(s, flush=True), swaps=swaps)
