"""Brute-force check of the optimal witnesses found by mn_search.c / mn_orderly.c,
and of the arithmetic margins used in the non-attainment argument."""
from fractions import Fraction
import math

def tern(x, n):
    return sum(((x >> i) & 1) * 3**i for i in range(n))

def is_ud(A, B, n):
    sums = {tern(a, n) + tern(b, n) for a in A for b in B}
    return len(sums) == len(A) * len(B)

W = {
    3: ([0, 7], [0, 1, 2, 3, 4, 5, 6]),
    4: ([0, 1, 2, 7, 13, 14], [3, 4, 7, 8, 11, 12]),
    5: ([0, 3, 12, 21, 26, 31], [0, 6, 7, 9, 11, 13, 14, 15, 16, 17, 18, 20, 22, 24, 25]),
}
M = {1: 2, 2: 6, 3: 14, 4: 36, 5: 90}
for n, (A, B) in W.items():
    assert is_ud(A, B, n) and len(A) * len(B) == M[n], n
    print(f"n={n}: |A|*|B| = {len(A)}*{len(B)} = {len(A)*len(B)} UD ok, rate {math.log2(M[n])/n:.6f}")
# Non-attainment margins: M(n)^6 < 240^n, i.e. log2 M(n)/n < log2(240)/6 <= C.
for n, m in M.items():
    assert m**6 < 240**n
    print(f"n={n}: M^6={m**6} < 240^n={240**n}; needed product for attainment >= {240**(n/6):.3f}")
# With the (independently re-verified) length-312 bound C > 1.3195151957:
L = 1.3195151957
for n in range(1, 8):
    print(f"n={n}: attainment needs |A||B| >= ceil(2^(n*L)) = {math.ceil(2**(n*L))}")
