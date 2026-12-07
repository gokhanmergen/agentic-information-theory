"""Weak-triple (first-order) analysis of local auxiliary-message corruption kernels
for 3-query LDC lower-bound attacks.  Companion to
attempts/locally-decodable-codes-3-query/2026-12-07-claude-opus-5-5-local-kernel-barrier.md

Checks:
 (A) exact identity E[Z prod_j g_j(w_j)] = sum_{S odd} s^S t^|S| prod_j ghat_j(S)
     on the noisy-parity triple law, by brute-force enumeration (exact rationals);
 (B) psi_r(a) = max_{p:{+-1}^r->[0,1], E p = a} sum_l |phat(l)|^3 by vertex enumeration,
     and the first-order cancellation point a_r = min{a : 8 psi_r(a) >= (1-2a)^3};
 (C) the golden barrier: 8 a^2 (1-a) = (1-2a)^3 at a = (3-sqrt5)/4.
Run: python3 local_kernel_barrier.py   (about 1 s, numpy only)
"""
import itertools
from fractions import Fraction as Q
from math import prod, sqrt
import numpy as np


def fourier(g, M):
    pts = list(itertools.product((-1, 1), repeat=M + 1))
    out = {}
    for S in itertools.chain.from_iterable(itertools.combinations(range(M + 1), k) for k in range(M + 2)):
        out[S] = sum(g[w] * prod(w[l] for l in S) for w in pts) / Q(len(pts))
    return out


def check_identity(M, kernels, s, t):
    """kernels: list of 3 dicts w->[−1,1]; s: aux target signs (s_0=1); exact law."""
    # message l has triple law (1 + z s_l t f0 f1 f2)/8, all three coords uniform, pairwise uniform
    lhs = Q(0)
    for z in (-1, 1):
        for F in itertools.product(itertools.product((-1, 1), repeat=3), repeat=M + 1):
            pr = Q(1, 2) * prod((1 + z * s[l] * t * F[l][0] * F[l][1] * F[l][2]) / Q(8) for l in range(M + 1))
            if pr == 0:
                continue
            w = [tuple(F[l][j] for l in range(M + 1)) for j in range(3)]
            lhs += pr * z * prod(kernels[j][w[j]] for j in range(3))
    fh = [fourier(k, M) for k in kernels]
    rhs = sum(prod(s[l] for l in S) * t ** len(S) * prod(f[S] for f in fh)
              for S in fh[0] if len(S) % 2 == 1)
    return lhs, rhs


def unanimous_kernel(M, a):
    """g(w) = w_0 (1 - 2 p(u)), u_l = w_0 w_l, p = 2^M a on {u = all -1}."""
    g = {}
    for w in itertools.product((-1, 1), repeat=M + 1):
        u = [w[0] * w[l] for l in range(1, M + 1)]
        p = (2 ** M) * a if all(x == -1 for x in u) else Q(0)
        g[w] = w[0] * (1 - 2 * p)
    return g


def psi(r, a):
    pts = np.array(list(itertools.product((-1, 1), repeat=r)), dtype=float)
    N = len(pts); m = a * N; k = int(np.floor(m)); fr = m - k
    best = 0.0
    for A in itertools.combinations(range(N), k):
        base = pts[list(A)].sum(0) if k else np.zeros(r)
        for i in ([i for i in range(N) if i not in A] if fr > 1e-12 else [None]):
            v = (base + (fr * pts[i] if i is not None else 0)) / N
            best = max(best, float(np.sum(np.abs(v) ** 3)))
    return best


def a_r(r):
    lo, hi = 0.1, 0.25
    for _ in range(45):
        mid = (lo + hi) / 2
        if 8 * psi(r, mid) >= (1 - 2 * mid) ** 3:
            hi = mid
        else:
            lo = mid
    return hi


if __name__ == "__main__":
    # (A) identity, M=2, unanimous kernel and a random-ish kernel, several t, sign patterns
    a = Q(1, 5)
    g = unanimous_kernel(2, a)
    h = {w: Q((hash(w) % 7) - 3, 4) for w in itertools.product((-1, 1), repeat=3)}
    for t in (Q(1, 3), Q(1), Q(-2, 5)):
        for s in ((1, -1, -1), (1, 1, -1)):
            lhs, rhs = check_identity(2, [g, h, g], s, t)
            assert lhs == rhs, (t, s, lhs, rhs)
    # first-order coefficient of the unanimous M=2 kernel: (1-2a)^3 - 16 a^3 (s=-1,-1)
    fh = fourier(g, 2)
    c1 = fh[(0,)] ** 3 - fh[(1,)] ** 3 - fh[(2,)] ** 3
    assert c1 == (1 - 2 * a) ** 3 - 16 * a ** 3
    print("(A) exact identity verified; c1(M=2 unanimous, a=1/5) =", c1)
    # (B) first-order cancellation points
    print("closed form r=2: 1/(2(1+2^(1/3))) =", 1 / (2 * (1 + 2 ** (1 / 3))))
    for r in (1, 2, 3, 4):
        print("(B) r =", r, " a_r =", round(a_r(r), 6))
    # (C) golden barrier
    ag = (3 - sqrt(5)) / 4
    print("(C) (3-sqrt5)/4 =", ag, " 8a^2(1-a) - (1-2a)^3 =", 8 * ag**2 * (1 - ag) - (1 - 2 * ag) ** 3)
