"""Exact check of the finite shortening-Turan inequality (Claim 1 of
2026-12-12-claude-opus-5-5-shortening-turan.md) on random indexed codes:

  sum_{i<d} N_i * C(n-i, n-m)  >=  C(n,m) * ( M^2 / (2^(n-m+1) A(m,d)) - M/2 ),

N_i = number of unordered index pairs at Hamming distance i (repeats allowed).
A(m,d) = largest binary code, from the classical table for m <= 7.
Exact rational arithmetic; seed 2026, 3000 random codes.
"""
import random
from fractions import Fraction
from math import comb

A = {}
for m in range(1, 8):
    A[(m, 1)] = 2 ** m
    A[(m, 2)] = 2 ** (m - 1)
A3 = {1: 1, 2: 1, 3: 2, 4: 2, 5: 4, 6: 8, 7: 16}
for m in range(3, 8):
    A[(m, 3)] = A3[m]
for m in range(4, 8):
    A[(m, 4)] = A3[m - 1]
for m, d in [(5, 5), (6, 5), (7, 5), (6, 6), (7, 6), (7, 7)]:
    A[(m, d)] = 2

rng = random.Random(2026)
checks = tight = 0
for _ in range(3000):
    n = rng.randint(3, 9)
    M = rng.randint(2, 40)
    code = [rng.getrandbits(n) for _ in range(M)]
    N = [0] * (n + 1)
    for j in range(M):
        for k in range(j + 1, M):
            N[bin(code[j] ^ code[k]).count("1")] += 1
    for m in range(1, min(n, 7) + 1):
        for d in range(1, m + 1):
            if (m, d) not in A:
                continue
            lhs = sum(N[i] * comb(n - i, n - m) for i in range(d))
            rhs = comb(n, m) * (Fraction(M * M, 2 ** (n - m + 1) * A[(m, d)]) - Fraction(M, 2))
            assert lhs >= rhs, (n, M, m, d, lhs, rhs)
            checks += 1
            tight += lhs == rhs
print(f"{checks} instances checked, {tight} with equality; all satisfy the inequality")
