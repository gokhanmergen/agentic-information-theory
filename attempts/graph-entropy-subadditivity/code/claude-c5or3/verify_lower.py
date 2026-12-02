"""Explicit independent sets: 80 in (C5^{v3})^{(x)2} and 800 in (C5^{v3})^{(x)3}, checked pairwise.

A vertex of (C5^{v3})^{(x)k} is a k-tuple of triples (u1,u2,u3) in Z_5^3.  Two distinct vertices are
non-adjacent iff in some block j the triples differ and no coordinate of the difference is +-1.
Construction (staggered forest, Euler budget k-1 on k blocks):
  * fibre 1 (u1) and fibre 2 (u2) and fibre 3 (u3) each get a block partition; on a block of size 2
    we use I5 = {(t, 2t)} (independent in C5 (x) C5), on a block of size 1 we use {0, 2}.
  k = 2:  u1: {1},{2} -> {0,2}^2 ;  u2: {1},{2} -> {0,2}^2 ;  u3: {1,2} -> I5     => 4*4*5 = 80
  k = 3:  u1: {1,2},{3} -> I5 x {0,2} ; u2: {1},{2,3} -> {0,2} x I5 ; u3: {1},{2},{3} -> {0,2}^3
          => 10 * 10 * 8 = 800.
Run: python verify_lower.py
"""
import itertools

I5 = [(t, (2 * t) % 5) for t in range(5)]
TWO = [0, 2]

def nonadj(u, v):
    k = len(u)
    for j in range(k):
        if u[j] != v[j] and all((a - b) % 5 in (0, 2, 3) for a, b in zip(u[j], v[j])):
            return True
    return False

def check(S):
    S = list(S)
    assert len(set(S)) == len(S)
    for i in range(len(S)):
        for j in range(i + 1, len(S)):
            if not nonadj(S[i], S[j]):
                return False
    return True

S2 = []
for a1, a2, b1, b2, (c1, c2) in itertools.product(TWO, TWO, TWO, TWO, I5):
    S2.append(((a1, b1, c1), (a2, b2, c2)))
print("k=2: size", len(S2), "independent:", check(S2))

S3 = []
for (a1, a2), a3, b1, (b2, b3), c1, c2, c3 in itertools.product(I5, TWO, TWO, I5, TWO, TWO, TWO):
    S3.append(((a1, b1, c1), (a2, b2, c2), (a3, b3, c3)))
print("k=3: size", len(S3), "independent:", check(S3))
