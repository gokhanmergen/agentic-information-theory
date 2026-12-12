#!/usr/bin/env python3
"""Reproducible numerics for
attempts/network-coding-zero-error-vs-vanishing-error/2026-12-12-claude-opus-5-5-adder-relativization-barrier.md

Part 1. Computes the AKKN threshold rho_*: the largest rho with
        rho <= 0.4228 + sqrt(1 - 2 rho). This is Austrin-Kaski-Koivisto-Nederlof 2018,
        Thm 1, applied with |A| = N^2 = 2^{(1-eps)T}, |B| = N = 2^{rho T}, eps = 1 - 2 rho.
        It also prints the symmetric bounds implied by the 2026 sum-rate preprints.
Part 2. Exhaustively checks the diagonal-binning coordination lemma (Claim 5) on a
        synthetic success set G in [M]^3 with error fraction eps. Every new message
        triple gets a common index j with a good diagonal tuple, and the sink recovers
        every new message with zero error. This checks the construction, not the
        asymptotics.
Run: python3 adder_barrier.py   (numpy only; seeds fixed; a few seconds)
"""
import itertools
import math

import numpy as np

# ---------- Part 1 ----------
C_AKKN = 0.4228


def f(r):
    """Increasing on [0, 1/2]; its root is rho_*."""
    return r - math.sqrt(max(0.0, 1 - 2 * r)) - C_AKKN


lo, hi = 0.0, 0.5
for _ in range(200):
    mid = (lo + hi) / 2
    if f(mid) < 0:
        lo = mid
    else:
        hi = mid
rho_star = hi
print(f"AKKN threshold rho_* = {rho_star:.6f}  (vanishing-error rate 0.5, gap {0.5 - rho_star:.6f})")
assert 0.4972 < rho_star < 0.4973
print(f"Yu 2026 (unrefereed):    C_sym(BAC) < {1.480063425539 / 2:.6f}  vs Shannon 0.75")
print(f"Zhang 2026 (unrefereed): C_sym(BAC) < {1.4884 / 2:.4f}    vs Shannon 0.75")


# ---------- Part 2 ----------
def check_binning(M, eps, N, L, seed):
    rng = np.random.default_rng(seed)
    assert N * L <= M and L <= M // 5
    good = rng.random((M, M, M)) >= eps  # success set G, i.i.d. bad entries
    bad_frac = 1 - good.mean()
    ok = False
    for attempt in range(100):
        perms = [rng.permutation(M) for _ in range(3)]
        # bin of new message y for source i: perms[i][y*L + j], j in [L]
        X = [perms[i][: N * L].reshape(N, L) for i in range(3)]
        index = {}
        ok = True
        for y in itertools.product(range(N), repeat=3):
            js = [j for j in range(L) if good[X[0][y[0], j], X[1][y[1], j], X[2][y[2], j]]]
            if not js:
                ok = False
                break
            index[y] = js[0]  # common coordination symbol sent to every encoder
        if ok:
            break
    assert ok, "no good binning found"
    inv = [np.argsort(perms[i]) for i in range(3)]
    # sink: the inner decoder is correct on good tuples; recover y_i = inv(x_i) // L
    seen = set()
    for y, j in index.items():
        x = tuple(int(X[i][y[i], j]) for i in range(3))
        assert good[x]
        yhat = tuple(int(inv[i][x[i]]) // L for i in range(3))
        assert yhat == y
        seen.add(x)
    assert len(seen) == N ** 3
    bound = N ** 3 * (eps * (M / (M - L)) ** 3) ** L
    print(f"M={M} eps={eps} (realized {bad_frac:.3f}) N={N} L={L}: zero error on all {N**3} triples "
          f"after {attempt + 1} draw(s); union-bound value N^3 (eps (M/(M-L))^3)^L = {bound:.3g}")


check_binning(M=64, eps=0.20, N=8, L=8, seed=1)
check_binning(M=80, eps=0.25, N=10, L=8, seed=2)
print("all checks passed")
