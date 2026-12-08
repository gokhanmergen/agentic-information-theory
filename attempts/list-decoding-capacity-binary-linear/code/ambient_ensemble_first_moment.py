"""Exact check of the ambient-ensemble first-moment bound (2026-12-08, claude-opus-5-5).

For U <= F_2^n of dimension D, B = Hamming ball B(0, r), M = 2^(n-D), q = floor(|B|/M),
and C uniform over k-dimensional subspaces of U, the claim is
    E[Y(C)] >= (L+1)! * M * binom(q, L+1) * prod_{i<L} (2^k - 2^i)/(2^D - 2^i),
where Y(C) = sum over cosets O' of C of the falling factorial (|B cap O'|)_{L+1}
(= number of ordered (L+1)-tuples of distinct ball points in a common coset of C).
Y(C) > 0 iff C is not (r, L)-list-decodable.  Everything is exact (Fractions).
"""
from fractions import Fraction
from itertools import combinations
from math import comb, factorial
import random

def span(vecs):
    s = {0}
    for v in vecs:
        s |= {x ^ v for x in s}
    return frozenset(s)

def subspaces(U_basis, k):
    """All k-dim subspaces of span(U_basis), as frozensets of ints."""
    U = sorted(span(U_basis))
    out = set()
    for comb_ in combinations([u for u in U if u], k):
        S = span(comb_)
        if len(S) == 2 ** k:
            out.add(S)
    return out

def falling(x, j):
    r = 1
    for i in range(j):
        r *= (x - i)
    return r

def coset_counts(C, ball):
    """|B cap O'| for each coset O' of C meeting the ball (rep = min element of x + C)."""
    counts = {}
    for x in ball:
        rep = min(x ^ c for c in C)
        counts[rep] = counts.get(rep, 0) + 1
    return counts

def run(n, D, r, k, L, seed):
    rng = random.Random(seed)
    while True:
        basis = [rng.randrange(1, 2 ** n) for _ in range(D)]
        if len(span(basis)) == 2 ** D:
            break
    ball = [x for x in range(2 ** n) if bin(x).count("1") <= r]
    subs = subspaces(basis, k)
    tot = Fraction(0)
    for C in subs:
        counts = coset_counts(C, ball)
        tot += sum(falling(v, L + 1) for v in counts.values())
    EY = tot / len(subs)
    M = 2 ** (n - D)
    q = len(ball) // M
    P = Fraction(1)
    for i in range(L):
        P *= Fraction(2 ** k - 2 ** i, 2 ** D - 2 ** i)
    bound = factorial(L + 1) * M * comb(q, L + 1) * P
    assert EY >= bound, (n, D, r, k, L, EY, bound)
    return EY, bound, len(subs)

if __name__ == "__main__":
    checks = 0
    for (n, D, r, k, L) in [(6, 5, 1, 2, 1), (6, 5, 1, 2, 2), (6, 4, 2, 2, 2), (6, 4, 2, 3, 3),
                            (7, 5, 2, 2, 2), (7, 5, 2, 3, 3), (7, 4, 2, 2, 2), (7, 6, 1, 2, 2),
                            (8, 5, 2, 2, 2), (8, 5, 3, 3, 3)]:
        for seed in range(3):
            EY, bound, ns = run(n, D, r, k, L, seed)
            checks += 1
            print(f"n={n} D={D} r={r} k={k} L={L} seed={seed} #C={ns} "
                  f"E[Y]={float(EY):.4f} bound={float(bound):.4f}")
    print(f"all {checks} checks passed")
