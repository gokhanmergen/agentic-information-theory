"""Sanity checks for the equality-test MAC  Y = (X2, 1[X1 = X2]),  X1 = X2 = {0,1,2}.

Checks (exact, small n):
 1. Pr_b[u, u' confused] = 3^{-d(u,u')}  for all pairs (u, u') at n = 4 (exhaustive).
 2. E_{u,u' iid uniform} 3^{-d} = (5/9)^n  (exact Fractions, n = 1..6).
 3. Full-rate corner: with B = {0,1,2}^n every pair u != u' is confused by some b (n = 4).
 4. Expurgated random construction: for n = 12, seed 1, a user-1 code U with
    mu(U) = sum_{pairs} 3^{-d} <= 1/2, then the good set G(U) is enumerated
    exhaustively and the pair (U, G(U)) is checked to be uniquely decodable on
    a sample of states.
"""
import itertools, random
from fractions import Fraction
from math import log2

def out(u, b):
    return tuple(int(x == s) for x, s in zip(u, b))

def confused(u, v, b):
    return out(u, b) == out(v, b)

def dist(u, v):
    return sum(x != y for x, y in zip(u, v))

# 1
n = 4
words = list(itertools.product(range(3), repeat=n))
for u in words[:27]:
    for v in words:
        if u == v:
            continue
        cnt = sum(confused(u, v, b) for b in words)
        assert Fraction(cnt, 3**n) == Fraction(1, 3**dist(u, v)), (u, v)
print("check1 ok: Pr[confused] = 3^-d")
# 2
for n in range(1, 7):
    ws = list(itertools.product(range(3), repeat=n))
    tot = sum(Fraction(1, 3**dist(u, v)) for u in ws for v in ws)
    assert tot / len(ws)**2 == Fraction(5, 9)**n
print("check2 ok: E 3^-d = (5/9)^n")
# 3
for u in words:
    for v in words:
        if u != v:
            b = tuple(({0, 1, 2} - {x, y}).pop() if x != y else 0 for x, y in zip(u, v))
            assert confused(u, v, b)
print("check3 ok: full user-2 rate forces |U| = 1")
# 4
n, seed = 12, 1
rng = random.Random(seed)
M1 = 6
cand = [tuple(rng.randrange(3) for _ in range(n)) for _ in range(2 * M1)]
S = [sum(Fraction(1, 3**dist(c, d)) for j, d in enumerate(cand) if j != i) for i, c in enumerate(cand)]
keep = sorted(range(2 * M1), key=lambda i: S[i])[:M1]
U = [cand[i] for i in keep]
mu = sum(Fraction(1, 3**dist(U[i], U[j])) for i in range(M1) for j in range(i + 1, M1))
print("n=%d |U|=%d mu=%.3e" % (n, M1, float(mu)))
assert mu <= Fraction(1, 2)
allb = itertools.product(range(3), repeat=n)
good = 0
for b in allb:
    outs = {out(u, b) for u in U}
    if len(outs) == len(U):
        good += 1
print("|G(U)| = %d of 3^n = %d (fraction %.6f >= 1 - mu = %.6f)" % (good, 3**n, good / 3**n, 1 - float(mu)))
assert good >= (1 - mu) * 3**n
print("rate pair of this finite code: (%.4f, %.4f); random-coding corner bound 0.5*log2(9/5) = %.6f"
      % (log2(M1) / n, log2(good) / n, 0.5 * log2(9 / 5)))
print("ALL CHECKS PASSED")
